import GroupApproximation.Growth.Loops.Statement
import GroupApproximation.Growth.Sign.Statement
import GroupApproximation.Growth.Window.Statement
import Mathlib.Analysis.Complex.Basic

/-!
# Local perturbations of growth on a ring: statements

Height functions on the ring `ZMod N` are ordered site by site.  In the rule `grow N` every local
minimum rises by two at rate one; its adjoint is `sink N`, where every local maximum falls.  A matrix
`K` on the paths in a window acts at each window of the ring; `total K` is the sum over all windows.

Let `B = total (strong m - 1)`: at rate one, each window makes the strong move.  Let `V` be a balanced
matrix with entries of any sign.  The statements:

* `Statement.dominated`: for increasing functions `F`, `G` the form of `V` is at most a constant times
  that of `B`, `|∑ F * V G| ≤ C * (-∑ F * B G)`.
* `Statement.ordered`: if `|k| ≤ k₀ M`, then `grow + M B + k V` and its adjoint keep order.
* `Statement.squeezed`: so, if `|k| ≤ k₀ M` and `C |k| ≤ M`, the quantity `J` for `grow + M B + k V` lies
  between its values for the two rules `grow + (M ± C |k|) B`, which have no perturbation.
* `Statement.changed`: for all square summable complex functions `G` the form of `V` is at most a constant
  times the sum over all flips of `|G (flip h) - G h| ^ 2`.

The constants depend on `m` and `V` only, not on the size of the ring, the times or the test functions.

These are steps towards the Kardar-Parisi-Zhang limit for exclusion processes of finite range with
drift.  That theorem was stated by J. Quastel and S. Sarkar, *Convergence of exclusion processes and
the KPZ equation to the KPZ fixed point* (this part was withdrawn in May 2025).

According to Lingfu Zhang's account in a public project history (`HISTORY.md` in
`nitromannitol/KPZ-universality-history`, added on 15 December 2026), Zongrui Yang sent a draft on 4
November that aimed to repair the comparison, a 61-page note is dated 16 November, and Zhang had the
fixed-time theorem formalized in Lean by 13 December, assuming the convergence of TASEP.  We found none
of these texts in public, so we could not compare.  The theorem is neither stated nor proved here.

That order gives a sign has a forerunner: T. Seppäläinen and S. Sethuraman, *Transience of second-class
particles and diffusive bounds for additive functionals in one-dimensional asymmetric exclusion
processes*, Ann. Probab. 31 (2003), 148-169, arXiv:math/0108171, second proof of Lemma 4.3.  They show
that the current of the totally asymmetric exclusion process in equilibrium has negatively correlated
increments: two expectations are monotone in opposite directions, and the inequality of Fortuin,
Kasteleyn and Ginibre gives the sign.
-/

set_option autoImplicit false

open Finset Matrix

namespace GroupApproximation.Growth.Window

open Sign (Op Bdd Dual Factor J)

/-- Height functions on the ring of `N` sites, ordered site by site.  For odd `N` there are none. -/
abbrev RingHeight (N : ℕ) : Type := {h : ZMod N → ℤ // Loops.IsHeight h}

variable {N m : ℕ}

/-- The steps of `h` in the closed window from `x` to `x + m + 1`. -/
def stepsAt (m : ℕ) (x : ZMod N) (h : RingHeight N) : Steps m :=
  Loops.steps (m + 1) x h.1

open Classical in
/-- The path in the window from `x` to `x + m + 1` is replaced by the one with the steps `s`, if this
fits to the heights at the two ends. -/
noncomputable def insertPath (x : ZMod N) (s : Steps m) (h : RingHeight N) : RingHeight N :=
  if e : SameEnds (stepsAt m x h) s ∧ Loops.IsHeight (Loops.put x s h.1) then
    ⟨Loops.put x s h.1, e.2⟩
  else h

/-- The matrix `K` acts in the window that starts at `x`. -/
noncomputable def act (K : Matrix (Steps m) (Steps m) ℝ) (x : ZMod N) : Op (RingHeight N) where
  toFun F h := ∑ s, K (stepsAt m x h) s * F (insertPath x s h)
  map_add' F G := by
    funext h
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ mul_left_comm _ _ _

/-- The matrix `K` acts in all windows. -/
noncomputable def total (N : ℕ) [NeZero N] (K : Matrix (Steps m) (Steps m) ℝ) :
    Op (RingHeight N) :=
  ∑ x : ZMod N, act K x

/-- The matrix of a map of the paths, minus the identity: the map is applied at rate one. -/
def jumpTo (f : Steps m → Steps m) : Matrix (Steps m) (Steps m) ℝ :=
  Matrix.of fun s t ↦ (if f s = t then 1 else 0) - if s = t then 1 else 0

/-- A path of two steps `down, up` becomes `up, down`. -/
def raise (s : Steps 1) : Steps 1 :=
  if s 0 = false ∧ s 1 = true then flip 0 s else s

/-- A path of two steps `up, down` becomes `down, up`. -/
def lower (s : Steps 1) : Steps 1 :=
  if s 0 = true ∧ s 1 = false then flip 0 s else s

/-- Every local minimum rises by two at rate one. -/
noncomputable def grow (N : ℕ) [NeZero N] : Op (RingHeight N) :=
  total N (jumpTo raise)

/-- Every local maximum falls by two at rate one. -/
noncomputable def sink (N : ℕ) [NeZero N] : Op (RingHeight N) :=
  total N (jumpTo lower)

/-- The reference function: is the height at `0` nonnegative? -/
noncomputable def front (h : RingHeight N) : ℝ :=
  if 0 ≤ h.1 0 then 1 else 0

/-- The test functions for one or several times: bounded, increasing and nonnegative.  The last one, `G`,
is equal to the reference function up to something summable.  Those in `l` are equal to `1` where the
reference function is `1`, up to something summable (`Factor`). -/
structure Tests (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ) : Prop where
  factor : ∀ p ∈ l, Factor (fun _ ↦ 1) front p.1
  mono : ∀ p ∈ l, Monotone p.1
  nonneg : ∀ p ∈ l, ∀ h, 0 ≤ p.1 h
  time : ∀ p ∈ l, 0 ≤ p.2
  bdd_last : Bdd G
  mono_last : Monotone G
  nonneg_last : ∀ h, 0 ≤ G h
  near_last : Summable fun h ↦ G h - front h

/-- The rule with the strong move at rate `M` and the perturbation `k V`. -/
noncomputable def perturbed (N : ℕ) [NeZero N] (V : Matrix (Steps m) (Steps m) ℝ) (M k : ℝ) :
    Op (RingHeight N) :=
  grow N + M • total N (strong m - 1) + k • total N V

/-- Its adjoint. -/
noncomputable def perturbedAdjoint (N : ℕ) [NeZero N] (V : Matrix (Steps m) (Steps m) ℝ) (M k : ℝ) :
    Op (RingHeight N) :=
  sink N + M • total N (strong m - 1) + k • total N Vᵀ

namespace Statement

/-- **Order dominates the perturbation.**  This is (2.1), summed over all heights and windows. -/
def dominated : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → ∀ F G : RingHeight N → ℝ,
      Bdd F → Monotone F → Monotone G → (Summable fun h ↦ G h - front h) →
        |∑' h, F h * total N V G h| ≤ C * -∑' h, F h * total N (strong m - 1) G h

/-- **A small perturbation keeps order**, and so does its adjoint. -/
def ordered : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N → ∀ M k : ℝ, |k| ≤ k₀ * M →
      Dual (fun _ ↦ 1) (perturbed N V M k) (perturbedAdjoint N V M k) ∧
        Sign.KeepsOrder (perturbed N V M k) ∧ Sign.KeepsOrder (perturbedAdjoint N V M k)

/-- **The squeeze (4.1).**  `J` for the perturbed rule lies between its values for two rules without a
perturbation, for one time or several. -/
def squeezed : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ C k₀ : ℝ, 0 < C ∧ 0 < k₀ ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N → ∀ M k : ℝ,
      |k| ≤ k₀ * M → C * |k| ≤ M → ∀ (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ),
        Tests l G →
          J (fun _ ↦ 1) front (perturbed N V (M + C * |k|) 0) l G ≤
              J (fun _ ↦ 1) front (perturbed N V M k) l G ∧
            J (fun _ ↦ 1) front (perturbed N V M k) l G ≤
              J (fun _ ↦ 1) front (perturbed N V (M - C * |k|) 0) l G

/-- **The perturbation is bounded by the energy of the flips**, for all square summable complex
functions. -/
def changed : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → ∀ G : RingHeight N → ℂ,
      (Summable fun h ↦ ‖G h‖ ^ 2) →
        ‖∑' h, (starRingEnd ℂ) (G h) *
            ∑ x : ZMod N, ∑ s, (V (stepsAt m x h) s : ℂ) * G (insertPath x s h)‖ ≤
          C * ∑' h, ∑ x : ZMod N, ∑ j : Fin m,
            ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2

end Statement

end GroupApproximation.Growth.Window
