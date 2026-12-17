import Mathlib
import GroupApproximation.Growth.Frame.Defs

/-!
# Reversible moves do not change the limit of a growing front: statements

The model is in `Defs.lean`.  This file has the statements that connect the parts of the proof, and
the two kinds of theorem at the end of it.

**Without any hypothesis.**  `EquilibriumSqueeze` and `CornerSqueeze`: for the rule with asymmetry
`c` and window moves at rate `k`, the quantity `J` lies between its values for two exclusion
processes (`k = 0`), one with the same `c` and one with a larger one, up to an error with an
arbitrarily small factor.  The upper bound has no error.

**Relative to a theorem of the literature.**  `SameLimit`: if the exclusion processes with all fixed
asymmetries have a common limit from every start of linear growth (`ExclusionLimit`), then the rules
with window moves have the same limit.  This is not a proof of the limit for the exclusion process.

The proof of the squeeze is one interpolation.  Let `R₀` and `R₁` be two rules.  Run `R₁` up to a
time and `R₀` afterwards; moving this time from one end to the other changes `J R₁` into `J R₀`
(`Interpolation`).  The derivative is a difference of `flipForm` and `windowForm`, both nonnegative
on increasing functions (`FormsNonneg`), and the second is at most a constant times the first, up
to an error that the energy controls (`Comparison`, `EnergyBound`). -/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GroupApproximation.Growth

universe u

/-- The rule of the theorems: the generator `L + c S + k S'`. -/
noncomputable abbrev grow (N m : ℕ) (a b c k : ℝ) : Rings Front (BoxClock N m) :=
  boxRule N m a b (1 + c) c k

/-- The same rule with the time reversed. -/
noncomputable abbrev growBack (N m : ℕ) (a b c k : ℝ) : Rings Front (BoxClock N m) :=
  boxRule N m a b c (1 + c) k

/-! ## Between the pieces -/

/-- Order: a rule maps increasing functions to increasing ones, and keeps the class `Rising`, with a
constant that does not depend on the box.  The same for products with such functions. -/
def KeepsRising : Prop :=
  ∀ (m : ℕ) (r D t₀ : ℝ), ∃ D' : ℝ, ∀ (N : ℕ) (a b p q k t : ℝ) (F G : Front → ℝ),
    |a| ≤ 1 → |b| ≤ 1 → 0 ≤ p → p ≤ r → 0 ≤ q → q ≤ r → 0 ≤ k → k ≤ r → 0 ≤ t → t ≤ t₀ →
    Rising D F → Rising D G →
      Rising D' ((boxRule N m a b p q k).semi t G) ∧ Rising D' fun h ↦ F h * G h

/-- Every function `IsTest` is `Rising`. -/
def TestRises : Prop :=
  ∀ (A : Finset ℤ) (z K : ℝ), A.Nonempty → ∃ D : ℝ, ∀ F, IsTest A z K F → Rising D F

/-- The sums that occur converge absolutely, for slopes that are not too large. -/
def Converges : Prop :=
  ∀ (N : ℕ) (a b D : ℝ) (F : Front → ℝ), |a - b| ≤ 1 / 2 → Rising D F →
    Summable fun h ↦ boxWeight N a b h * |F h - isUp h|

/-- The adjoint: turning the time round exchanges the rates `p` and `q`, and gives the factor
`exp ((p - q) * cornerRate a b * t)`. -/
def AdjointRule : Prop :=
  ∀ (N m : ℕ) (a b p q k t M : ℝ) (F G : Front → ℝ), 0 < N → 0 ≤ p → 0 ≤ q → 0 ≤ k → 0 ≤ t →
    (∀ h, |F h| ≤ M) → (Summable fun h ↦ boxWeight N a b h * |G h|) →
    (Summable fun h ↦ boxWeight N a b h * |(boxRule N m a b p q k).semi t G h|) ∧
    ∑' h, boxWeight N a b h * (F h * (boxRule N m a b p q k).semi t G h) =
      Real.exp ((p - q) * cornerRate a b * t) *
        ∑' h, boxWeight N a b h * ((boxRule N m a b q p k).semi t F h * G h)

/-- **Interpolation between two rules on one interval of time.**  `B` is what lies before the
interval, `G` what lies after it.  There is no derivative in the rates. -/
def Interpolation : Prop :=
  ∀ (N m : ℕ) (a b c₀ k₀ c₁ k₁ t D : ℝ) (B G : Front → ℝ), 0 < N → |a - b| ≤ 1 / 2 →
    0 ≤ c₀ → 0 ≤ k₀ → 0 ≤ c₁ → 0 ≤ k₁ → 0 ≤ t → Monotone B → (∀ h, 0 ≤ B h ∧ B h ≤ 1) →
    Rising D G →
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 t ∧
      ∑' h, boxWeight N a b h *
          (B h * ((grow N m a b c₀ k₀).semi t G h - (grow N m a b c₁ k₁).semi t G h)) =
        ∫ s in (0 : ℝ)..t, f s ∧
      ∀ s ∈ Icc 0 t,
        let U := (growBack N m a b c₁ k₁).semi (t - s) B
        let V := (grow N m a b c₀ k₀).semi s G
        (c₁ ≤ c₀ → f s ≤ Real.exp (cornerRate a b * (t - s)) *
          ((k₁ - k₀) * windowForm N m a b U V - (c₀ - c₁) / 2 * flipForm N a b U V)) ∧
        (c₀ ≤ c₁ → Real.exp (cornerRate a b * (t - s)) *
          ((k₁ - k₀) * windowForm N m a b U V + (c₁ - c₀) / 2 * flipForm N a b U V) ≤ f s)

/-- Both forms are nonnegative on increasing functions, and `windowForm` is symmetric, as `flipForm`
is by definition.  For the windows the sign is the inequality of Fortuin, Kasteleyn and Ginibre. -/
def FormsNonneg : Prop :=
  ∀ (N m : ℕ) (a b D : ℝ) (B G : Front → ℝ), |a - b| ≤ 1 / 2 → Monotone B →
    (∀ h, 0 ≤ B h ∧ B h ≤ 1) → Rising D G →
    0 ≤ flipForm N a b B G ∧ 0 ≤ windowForm N m a b B G ∧
      (Rising D B → windowForm N m a b B G = windowForm N m a b G B)

/-- **Energy.**  The energy that the forward function spends is at most its variance at the end, and
the same for the backward function. -/
def EnergyBound : Prop :=
  ∀ (N m : ℕ) (a b c k t D : ℝ) (G : Front → ℝ), 0 < N → |a - b| ≤ 1 / 2 → 0 ≤ c → 0 ≤ k →
    0 ≤ t → Rising D G →
    (let V := fun s ↦ (grow N m a b c k).semi s G
     IntervalIntegrable (fun s ↦ flipForm N a b (V s) (V s)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, Real.exp (cornerRate a b * (t - s)) * flipForm N a b (V s) (V s) ≤
        2 * ∑' h, boxWeight N a b h * (V t h * (1 - V t h))) ∧
    (let U := fun s ↦ (growBack N m a b c k).semi s G
     IntervalIntegrable (fun s ↦ flipForm N a b (U s) (U s)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, Real.exp (cornerRate a b * s) * flipForm N a b (U s) (U s) ≤
        2 * (Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * (U t h * (1 - U t h))))

/-- **Local comparison.**  Fix `m`, bounds `0 < c₀ ≤ p, q` and `k ≤ k₁`, and `ε > 0`.  Then there
is a constant `C` such that the following holds with a time step `δ ≤ 1/2` that may depend on the
rates.  If one of two increasing functions has been moved by the rule for the time `δ`, then
`windowForm` is at most `C * flipForm`, up to `ε` times the energies of the one function now and of
the other before this time step, and up to an error `e` that disappears in large boxes.  The
constant `C` depends neither on an upper bound for `p` and `q` nor on the box, the slopes or the
functions. -/
def Comparison : Prop :=
  ∀ (m : ℕ) (c₀ k₁ ε : ℝ), 0 < c₀ → 0 ≤ k₁ → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ p q : ℝ, c₀ ≤ p → c₀ ≤ q → |p - q| ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ D e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b k : ℝ) (B G : Front → ℝ),
        |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 0 ≤ k → k ≤ k₁ → Monotone B → (∀ h, 0 ≤ B h ∧ B h ≤ 1) →
        Rising D G →
        let V := (boxRule N m a b p q k).semi δ G
        windowForm N m a b B V ≤ C * flipForm N a b B V +
          ε * (flipForm N a b B B + flipForm N a b G G) + e

/-! ## Theorem A: the squeeze, without any hypothesis -/

/-- **The squeeze in equilibrium.**  `F` and `G` depend on the heights at the sites in `A`, at the
beginning and at time `T`.  The number `K` is the width of both, `boxSize` the mean size of the
fluctuation of the exclusion process with the larger asymmetry `c'`. -/
def EquilibriumSqueeze : Prop :=
  ∀ (m : ℕ) (c k ε : ℝ), 0 < c → 0 ≤ k → 0 < ε → ∃ c' : ℝ, c ≤ c' ∧ ∀ T : ℝ, 1 ≤ T →
    ∀ (A : Finset ℤ) (K : ℝ), 0 ≤ K → A.Nonempty → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F G : Front → ℝ,
      IsTest A 0 K F → IsTest A (T / 2) K G →
      boxJ N 0 0 (grow N m 0 0 c k) [(F, T)] G ≤ boxJ N 0 0 (grow N m 0 0 c 0) [(F, T)] G ∧
      boxJ N 0 0 (grow N m 0 0 c' 0) [(F, T)] G -
          ε * (1 + K + ∑ x ∈ A, √|(x : ℝ)| + boxSize N (grow N m 0 0 c' 0) T) ≤
        boxJ N 0 0 (grow N m 0 0 c k) [(F, T)] G

/-- The functions `F i` at the beginning of the `i`-th of the intervals of time `t i * ρ ^ 3`, and
`G` at the end, are test functions on the scale `ρ`: each is centred at the mean height at its
time, its width is at most `Q * ρ`, and it depends on at most `Q` sites within the distance `Q * ρ
^ 2`. -/
def OnScale (Q ρ : ℝ) : ℝ → List ((Front → ℝ) × ℝ) → (Front → ℝ) → Prop
  | s, [], G => ∃ A : Finset ℤ, A.Nonempty ∧ (A.card : ℝ) ≤ Q ∧ (∀ x ∈ A, |(x : ℝ)| ≤ Q * ρ ^ 2) ∧
      IsTest A (s / 2) (Q * ρ) G
  | s, (F, t) :: l, G => (∃ A : Finset ℤ, A.Nonempty ∧ (A.card : ℝ) ≤ Q ∧
      (∀ x ∈ A, |(x : ℝ)| ≤ Q * ρ ^ 2) ∧ IsTest A (s / 2) (Q * ρ) F) ∧ ρ ^ 3 / Q ≤ t ∧
      t ≤ Q * ρ ^ 3 ∧ OnScale Q ρ (s + t) l G

/-- **The squeeze for corners, at finitely many times.**  Heights are measured in units of `ρ`,
distances in units of `ρ ^ 2` and times in units of `ρ ^ 3`; the slopes are `a / ρ` and `b / ρ` with
`a ≠ b`.  No bound for the fluctuations enters. -/
def CornerSqueeze : Prop :=
  ∀ (m n : ℕ) (c k ε a b Q : ℝ), 0 < c → 0 ≤ k → 0 < ε → a ≠ b → 1 ≤ Q →
    ∃ c' : ℝ, c ≤ c' ∧ ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), l.length = n → OnScale Q ρ 0 l G →
        boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c k) l G ≤
          boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) l G ∧
        boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c' 0) l G - ε * ρ ≤
          boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c k) l G

/-! ## The process on the line -/

/-- The generator on the line, for functions of finitely many heights: at every site `y` a minimum
rises at rate `p`, a maximum falls at rate `q`, and the window `{y + 1, ..., y + m}` is drawn anew
at rate `k`.  Only finitely many `y` contribute. -/
noncomputable def lineGen (m : ℕ) (p q k : ℝ) (G : Front → ℝ) (h : Front) : ℝ :=
  ∑' y : ℤ, (p * (G (h.up y) - G h) + q * (G (h.down y) - G h) + k * (windowMean m y G h - G h))

/-- `G` is bounded and depends on the heights at finitely many sites. -/
def IsLocal (G : Front → ℝ) : Prop :=
  (∃ M, ∀ h, |G h| ≤ M) ∧
    ∃ A : Finset ℤ, ∀ h g : Front, (∀ x ∈ A, h x = g x) → G h = G g

/-- `X t` is a process on the line that grows by the rule with the rates `1 + c`, `c`, `k`, from the
fixed start `h₀`: its heights are right continuous in time, and for every function `G` of finitely
many heights `G (X t) - ∫ (generator of G) (X s) ds` is a martingale. -/
structure GrowsFrom {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ) (c k : ℝ) (h₀ : Front)
    (X : ℝ≥0 → Ω → Front) : Prop where
  prob : IsProbabilityMeasure P
  measurable : ∀ t, Measurable (X t)
  start : ∀ᵐ ω ∂P, X 0 ω = h₀
  right : ∀ ω t (x : ℤ), ∀ᶠ s in 𝓝[>] t, X s ω x = X t ω x
  martingale : ∀ G : Front → ℝ, IsLocal G → ∀ s t : ℝ≥0, s ≤ t → ∀ (l : List ((Front → ℝ) × ℝ≥0)),
    (∀ g ∈ l, IsLocal g.1 ∧ g.2 ≤ s) →
      ∫ ω, (G (X t ω) - G (X s ω) - ∫ r in (s : ℝ)..t, lineGen m (1 + c) c k G (X r.toNNReal ω)) *
        (l.map fun g ↦ g.1 (X g.2 ω)).prod ∂P = 0

/-- The process on the line exists from every start. -/
def LineExists : Prop :=
  ∀ (m : ℕ) (c k : ℝ) (h₀ : Front), 0 ≤ c → 0 ≤ k →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → Front),
      GrowsFrom P m c k h₀ X

/-- The product of functions at finitely many times along a path of the process on the line; the
list is read as in `chain`. -/
noncomputable def lineChain {Ω : Type u} (X : ℝ≥0 → Ω → Front) :
    ℝ → List ((Front → ℝ) × ℝ) → (Front → ℝ) → Ω → ℝ
  | s, [], G => fun ω ↦ G (X s.toNNReal ω)
  | s, (F, t) :: l, G => fun ω ↦ F (X s.toNNReal ω) * lineChain X (s + t) l G ω

/-- **From boxes to the line.**  For a fixed start the boxes converge to the line, uniformly in the
start; so every process on the line that grows by the rule has the same law. -/
def BoxesFollow : Prop :=
  ∀ (m : ℕ) (c k ε t₀ : ℝ) (n : ℕ) (A : Finset ℤ), 0 ≤ c → 0 ≤ k → 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (a b : ℝ) (h₀ : Front) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ) (Ω : Type u)
      (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → Front), GrowsFrom P m c k h₀ X →
      l.length = n →
      (∀ F ∈ G :: l.map Prod.fst, (∀ h, |F h| ≤ 1) ∧
        ∀ h g : Front, (∀ x ∈ A, h x = g x) → F h = F g) →
      (∀ g ∈ l, 0 ≤ g.2 ∧ g.2 ≤ t₀) →
      |chain (grow N m a b c k) l G h₀ - ∫ ω, lineChain X 0 l G ω ∂P| ≤ ε

/-! ## Theorem B: the limit, relative to the limit of the exclusion processes -/

/-- The rescaled height, with the scaling of arXiv:2412.18117 for the velocity `0` and `ε = 2 / T`,
at the place `p.1` and the time `p.2`:
`-(T/2)^(-1/3) * (h_{tT}(2 x (T/2)^(2/3)) - t T / 2)`, read at the nearest site on the left. -/
noncomputable def rescaled (T : ℝ) (X : ℝ≥0 → Front) (p : ℝ × ℝ) : ℝ :=
  -((T / 2) ^ (-(1 / 3) : ℝ) *
    (X (p.2 * T).toNNReal ⌊2 * p.1 * (T / 2) ^ (2 / 3 : ℝ)⌋ - p.2 * T / 2))

/-- The starts `h n`, rescaled with the times `T n → ∞`, converge to `f` uniformly on compact sets,
and all lie between two lines `± A (1 + |x|)`. -/
structure StartsConverge (T : ℕ → ℝ) (h : ℕ → Front) (f : C(ℝ, ℝ)) : Prop where
  times : Tendsto T atTop atTop
  bound : ∃ A : ℝ, ∀ n x, |rescaled (T n) (fun _ ↦ h n) (x, 0)| ≤ A * (1 + |x|)
  conv : ∀ B : ℝ, TendstoUniformlyOn (fun n x ↦ rescaled (T n) (fun _ ↦ h n) (x, 0)) (⇑f) atTop
    (Icc (-B) B)

/-- `limit f pts` is the limit law of the rescaled heights at the finitely many places and times
`pts`, for all rules with the rates `1 + c`, `c`, `k`, where `(c, k)` is in `S`, and for all starts
that converge to `f`. -/
def HasLimit (m : ℕ) (S : Set (ℝ × ℝ))
    (limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)) : Prop :=
  ∀ q ∈ S, ∀ (f : C(ℝ, ℝ)) (T : ℕ → ℝ) (h : ℕ → Front), StartsConverge T h f →
    ∀ (n : ℕ) (pts : Fin n → ℝ × ℝ), (∀ i, 0 < (pts i).2) →
      ∀ (Ω : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (P : ∀ j, Measure (Ω j))
        (X : ∀ j, ℝ≥0 → Ω j → Front), (∀ j, GrowsFrom (P j) m q.1 q.2 (h j) (X j)) →
        ∀ g : BoundedContinuousFunction (Fin n → ℝ) ℝ,
          Tendsto (fun j ↦ ∫ ω, g (fun i ↦ rescaled (T j) (fun t ↦ X j t ω) (pts i)) ∂(P j)) atTop
            (𝓝 (∫ z, g z ∂(limit f n pts : Measure (Fin n → ℝ))))

/-- **Hypothesis from the literature.**  The exclusion processes with rates `1 + c` and `c`, for
all fixed `c ≥ 0`, have a common limit from every start of linear growth.  This is A. Aggarwal, I.
Corwin, M. Hegde, arXiv:2412.18117, Theorem 2.10, for the velocity `0`; there the limit is
identified: it is the KPZ fixed point started from `f`.  Here only its existence and its
independence of `c` are used. Nothing in this library proves it. -/
structure ExclusionLimit where
  /-- the limit law, for a start and for finitely many places and times -/
  limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)
  /-- it is the limit for every fixed asymmetry -/
  hasLimit : HasLimit 0 {q | 0 ≤ q.1 ∧ q.2 = 0} limit

/-- **Theorem B, relative to `ExclusionLimit`.**  Windows of any size, drawn anew at any rate, do
not change the limit of the exclusion process, from any start of linear growth, at finitely many
places and times jointly. -/
def SameLimit : Prop :=
  ∀ (H : ExclusionLimit) (m : ℕ), HasLimit m {q | 0 ≤ q.1 ∧ 0 ≤ q.2} H.limit

end GroupApproximation.Growth
