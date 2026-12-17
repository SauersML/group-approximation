import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.ProductMeasure
import GroupApproximation.Growth.Line.Moves

/-!
# Heights on a ring and on the line, and rules that act on them: definitions

`Height V` is defined for any set of sites `V` with a next site `x + 1`: the ring `ZMod N` and the line
`ℤ`.  A *rule* is a real matrix `Q` on the step patterns of a window: at each place `x` the pattern `s`
of the steps from `x` to `x + m + 1` is replaced by the pattern `t` at rate `Q s t`.  `ruleMoves Q V` is
the rule at all places of `V`.  At the start the height at `0` is `0`; on the ring all shapes have the
same weight (`shapeMean`), on the line the steps are independent and fair (`walkMean`).
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal

namespace GroupApproximation.Growth.Line

/-! ## Heights on the ring and on the line -/

/-- Height functions on the sites `V`: neighbouring heights differ by one, and the height at `0` is
even.  On the ring `V = ZMod N` they exist only for even `N`. -/
def Height (V : Type) [AddCommGroupWithOne V] : Type :=
  {h : V → ℤ // Even (h 0) ∧ ∀ x, h (x + 1) = h x + 1 ∨ h (x + 1) = h x - 1}

instance {V : Type} [AddCommGroupWithOne V] : MeasurableSpace (Height V) :=
  MeasurableSpace.comap (fun h : Height V ↦ h.1) inferInstance

/-- The pattern of the `m + 1` steps on a closed window with `m` inner sites; `true` is a step up. -/
abbrev Pattern (m : ℕ) : Type := Fin (m + 1) → Bool

/-- The height after `k` steps of the pattern, from the height `0`. -/
def rise {m : ℕ} (s : Pattern m) (k : ℕ) : ℤ :=
  ∑ i : Fin (m + 1), if (i : ℕ) < k then (if s i then 1 else -1) else 0

namespace Height

variable {V : Type} [AddCommGroupWithOne V]

/-- All heights are raised by `2 * u`. -/
def shift (u : ℤ) (h : Height V) : Height V :=
  ⟨fun x ↦ h.1 x + 2 * u, h.2.1.add (even_two_mul u), fun x ↦ by
    rcases h.2.2 x with e | e
    · exact Or.inl (by rw [e]; ring)
    · exact Or.inr (by rw [e]; ring)⟩

/-- The pattern of the steps from `x` to `x + m + 1`. -/
def pattern (m : ℕ) (x : V) (h : Height V) : Pattern m :=
  fun i ↦ decide (h.1 (x + ((i + 1 : ℕ) : V)) = h.1 (x + ((i : ℕ) : V)) + 1)

/-- `g` arises from `h` by putting the pattern `t` at the place `x`: in the window the heights are those
of `t`, elsewhere nothing changes. -/
def IsPut {m : ℕ} (x : V) (t : Pattern m) (h g : Height V) : Prop :=
  (∀ k : ℕ, k ≤ m + 1 → g.1 (x + (k : V)) = h.1 x + rise t k) ∧
    ∀ z, (∀ k : ℕ, k ≤ m + 1 → z ≠ x + (k : V)) → g.1 z = h.1 z

open Classical in
/-- Put the pattern `t` at the place `x` if this is possible, otherwise change nothing. -/
noncomputable def put {m : ℕ} (x : V) (t : Pattern m) (h : Height V) : Height V :=
  if H : ∃ g, IsPut x t h g then H.choose else h

/-- A height function on the ring, read as a periodic height function on the line. -/
def unroll {N : ℕ} (h : Height (ZMod N)) : Height ℤ :=
  ⟨fun x ↦ h.1 (x : ZMod N), by simpa using h.2.1, fun x ↦ by simpa using h.2.2 (x : ZMod N)⟩

end Height

/-- A rule: the pattern `s` in a window is replaced by the pattern `t` at rate `Q s t`.  The heights at
the ends of the window stay, and rows sum to zero.  Entries off the diagonal may be negative. -/
structure IsRule {m : ℕ} (Q : Matrix (Pattern m) (Pattern m) ℝ) : Prop where
  ends : ∀ s t, Q s t ≠ 0 → rise s (m + 1) = rise t (m + 1)
  row_sum : ∀ s, ∑ t, Q s t = 0

/-- The rule `Q` at all places `x` of `V`. -/
noncomputable def ruleMoves {m : ℕ} (Q : Matrix (Pattern m) (Pattern m) ℝ) (V : Type)
    [AddCommGroupWithOne V] : Moves V V ℤ (Height V) where
  val h := h.1
  move x :=
    { toFun := fun F h ↦ ∑ t, Q (h.pattern m x) t * F (h.put x t)
      map_add' := fun F G ↦ by
        funext h
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a F ↦ by
        funext h
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring }

/-- Large even numbers. -/
def evens : Filter ℕ := atTop ⊓ 𝓟 {N | Even N}

/-! ### The starts -/

/-- The mean over all shapes on the ring, that is, over all height functions with height `0` at the
site `0`, all with the same weight. -/
noncomputable def shapeMean (N : ℕ) (F : Height (ZMod N) → ℝ) : ℝ :=
  (∑ᶠ (h ∈ {h : Height (ZMod N) | h.1 0 = 0}), F h) / {h : Height (ZMod N) | h.1 0 = 0}.ncard

/-- A step up or down. -/
def stepOf (b : Bool) : ℤ := if b then 1 else -1

/-- The heights on the line with height `0` at the site `0`, if `s x` is the step from `x` to `x + 1`. -/
def walkHeight (s : ℤ → Bool) : ℤ → ℤ
  | Int.ofNat n => ∑ i ∈ Finset.range n, stepOf (s (i : ℤ))
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), stepOf (s (-((i : ℤ) + 1)))

theorem walkHeight_succ (s : ℤ → Bool) (x : ℤ) :
    walkHeight s (x + 1) = walkHeight s x + stepOf (s x) := by
  rcases x with n | n
  · exact Finset.sum_range_succ (fun i : ℕ ↦ stepOf (s (i : ℤ))) n
  · rcases n with _ | n
    · change (0 : ℤ) = -∑ i ∈ Finset.range 1, stepOf (s (-((i : ℤ) + 1))) + stepOf (s (-1))
      rw [Finset.sum_range_one]
      norm_num
    · change -∑ i ∈ Finset.range (n + 1), stepOf (s (-((i : ℤ) + 1))) =
        -∑ i ∈ Finset.range (n + 1 + 1), stepOf (s (-((i : ℤ) + 1))) +
          stepOf (s (Int.negSucc (n + 1)))
      rw [Finset.sum_range_succ _ (n + 1), Int.negSucc_eq]
      ring

/-- The height function on the line with height `0` at the site `0` and the given steps. -/
def walk (s : ℤ → Bool) : Height ℤ :=
  ⟨walkHeight s, by
    change Even (∑ i ∈ Finset.range 0, stepOf (s (i : ℤ)))
    simp, fun x ↦ by
    rw [walkHeight_succ]
    cases s x
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- One fair step. -/
noncomputable def fairStep : Measure Bool :=
  (2⁻¹ : ℝ≥0) • (Measure.dirac true + Measure.dirac false)

/-- The mean over the height functions on the line with height `0` at the site `0` and independent fair
steps. -/
noncomputable def walkMean (F : Height ℤ → ℝ) : ℝ :=
  ∫ s, F (walk s) ∂Measure.infinitePi fun _ : ℤ ↦ fairStep

/-! ### What is measured -/

/-- A function of finitely many real numbers with values in `[0, 1]`, equal to `1` if all of them are
large and to `0` if all of them are very negative. -/
structure IsProfile {K : Type} (ψ : (K → ℝ) → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ ψ z
  le_one : ∀ z, ψ z ≤ 1
  ends : ∃ B : ℝ, (∀ z, (∀ k, B ≤ z k) → ψ z = 1) ∧ ∀ z, (∀ k, z k ≤ -B) → ψ z = 0

/-- The function `ψ` of the heights at the sites `x k`, all lowered by `a`. -/
def look {K V : Type} [AddCommGroupWithOne V] (x : K → V) (a : ℝ) (ψ : (K → ℝ) → ℝ)
    (h : Height V) : ℝ :=
  ψ fun k ↦ (h.1 (x k) : ℝ) - a

/-- The quantity `J`: the sum over all even heights `2 * u` at the origin of the mean of `Φ` minus the
indicator that this height is not negative.  Here `m` is the mean for starts with height `0`. -/
noncomputable def excess {V : Type} [AddCommGroupWithOne V] (m : (Height V → ℝ) → ℝ)
    (Φ : Height V → ℝ) : ℝ :=
  ∑' u : ℤ, m fun h ↦ Φ (h.shift u) - if 0 ≤ u then 1 else 0

/-- The mean of `|h_t(0) - a|`, written as the limit of the means of `min |h_t(0) - a| L`. -/
noncomputable def size {V : Type} [AddCommGroupWithOne V] (m : (Height V → ℝ) → ℝ)
    (P : ℝ → (Height V → ℝ) → Height V → ℝ) (t a : ℝ) : ℝ :=
  ⨆ L : ℕ, m (P t fun g ↦ min |(g.1 0 : ℝ) - a| L)

end GroupApproximation.Growth.Line
