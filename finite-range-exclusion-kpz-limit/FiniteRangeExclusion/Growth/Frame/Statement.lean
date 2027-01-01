/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Defs

/-!
# Reversible moves do not change the limit of a growing front: statements

These are definitions of propositions, not theorems; what is proved is in the files that prove it.

The model is in `Defs.lean`.  This file has the statements that connect the parts of the proof, and
the statement of the squeeze.  None of them takes a hypothesis from the literature.

`EquilibriumSqueeze` and `CornerSqueeze`: for the rule with asymmetry `c` and window moves at rate
`k`, the quantity `J` lies between its values for two exclusion processes (`k = 0`), one with the
same `c` and one with a larger one, up to an error with an arbitrarily small factor. The upper
bound has no error.  `SizeOfGrowth` and `SizeFromBelow` are what follows for the size of the
fluctuations.

The proof of the squeeze is one interpolation.  Let `R₀` and `R₁` be two rules.  Run `R₁` up to a
time and `R₀` afterwards; moving this time from one end to the other changes `J R₁` into `J R₀`
(`Interpolation`).  The derivative is a difference of `flipForm` and `windowForm`, both nonnegative
on increasing functions (`FormsNonneg`), and the second is at most a constant times the first, up
to an error that the energy controls (`Comparison`, `EnergyBound`). -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace FiniteRangeExclusion.Growth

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
        |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 0 ≤ k → k ≤ k₁ → Rising D B → Rising D G →
        let V := (boxRule N m a b p q k).semi δ G
        windowForm N m a b B V ≤ C * flipForm N a b B V +
          ε * (flipForm N a b B B + flipForm N a b G G) + e

/-- **What the energy costs in equilibrium.**  For test functions of the heights at the sites in
`A`, centred at the mean height, the variances at the end are at most a constant times the width,
the roughness of the front, and the size of the fluctuation at the site `0`. -/
def FlatEndValues : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (c k T K : ℝ) (A : Finset ℤ), 0 ≤ c → 0 ≤ k → 0 ≤ T → 0 ≤ K →
    A.Nonempty → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F G : Front → ℝ, IsTest A 0 K F → IsTest A (T / 2) K G →
      ∑' h, boxWeight N 0 0 h *
          ((grow N m 0 0 c k).semi T G h * (1 - (grow N m 0 0 c k).semi T G h)) ≤
        C * (1 + K + ∑ x ∈ A, √|(x : ℝ)| + boxSize N (grow N m 0 0 c k) T) ∧
      ∑' h, boxWeight N 0 0 h *
          ((growBack N m 0 0 c k).semi T F h * (1 - (growBack N m 0 0 c k).semi T F h)) ≤
        C * (1 + K + ∑ x ∈ A, √|(x : ℝ)| + boxSize N (grow N m 0 0 c k) T)

/-- The indicator that the height at the site `0` is at least `z`. -/
noncomputable def above (z : ℝ) (h : Front) : ℝ :=
  if z ≤ (h 0 : ℝ) then 1 else 0

/-- **The size of the fluctuations is a value of `J`**, up to an additive constant: the mean of
`h_T(0) - T / 2` is `0`, so half of the mean of its absolute value comes from below. -/
def SizeFromJ : Prop :=
  ∀ (N m : ℕ) (c k T : ℝ), 0 < N → 0 ≤ c → 0 ≤ k → 0 ≤ T →
    -(boxSize N (grow N m 0 0 c k) T / 4) - 1 ≤
        boxJ N 0 0 (grow N m 0 0 c k) [(above 0, T)] (above (T / 2)) ∧
      boxJ N 0 0 (grow N m 0 0 c k) [(above 0, T)] (above (T / 2)) ≤
        -(boxSize N (grow N m 0 0 c k) T / 4)

/-! ## The statement of theorem A: the squeeze, with no hypothesis in it -/

/-- **The squeeze in equilibrium.**  `F` and `G` depend on the heights at the sites in `A`, at the
beginning and at time `T`.  The number `K` is the width of both, `boxSize` the mean size of the
fluctuation of the exclusion process with the larger asymmetry `c'`. -/
def EquilibriumSqueeze : Prop :=
  ∀ (m : ℕ) (c k ε : ℝ), 0 ≤ c → 0 ≤ k → 0 < ε → ∃ c' : ℝ, c ≤ c' ∧ ∀ T : ℝ, 1 ≤ T →
    ∀ (A : Finset ℤ) (K : ℝ), 0 ≤ K → A.Nonempty → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F G : Front → ℝ,
      IsTest A 0 K F → IsTest A (T / 2) K G →
      boxJ N 0 0 (grow N m 0 0 c k) [(F, T)] G ≤ boxJ N 0 0 (grow N m 0 0 c 0) [(F, T)] G ∧
      boxJ N 0 0 (grow N m 0 0 c' 0) [(F, T)] G -
          ε * (1 + K + ∑ x ∈ A, √|(x : ℝ)| + boxSize N (grow N m 0 0 c' 0) T) ≤
        boxJ N 0 0 (grow N m 0 0 c k) [(F, T)] G

/-- **Order between the rules.**  `J` goes down when the asymmetry `c` or the rate `k` of the
windows goes up, in every box and at every time.  This is the half of the squeeze that has no
error. -/
def Falls : Prop :=
  ∀ (N m : ℕ) (a b c₀ k₀ c₁ k₁ t D : ℝ) (F G : Front → ℝ), 0 < N → |a| ≤ 1 → |b| ≤ 1 →
    |a - b| ≤ 1 / 2 → 0 ≤ c₀ → 0 ≤ k₀ → c₀ ≤ c₁ → k₀ ≤ k₁ → 0 ≤ t → Rising D F → Rising D G →
      boxJ N a b (grow N m a b c₁ k₁) [(F, t)] G ≤ boxJ N a b (grow N m a b c₀ k₀) [(F, t)] G

/-- **The lower half of the squeeze**, on one interval of time.  For the rule with asymmetry `c` and
window moves at rate `k` there is a larger asymmetry `c'` such that `J` for the exclusion process
with `c'` exceeds `J` for the rule by at most a small multiple of two variances at the ends of the
interval: that of the forward function `V` and that of the backward function `U`.  Here `V` belongs
to the exclusion process with `c'`, and `U` to the rule with asymmetry `max c 1` and window moves at
rate `k`, with the time reversed.  A further error `η`, as small as one likes, vanishes in large
boxes.  The number `c'` depends on `m`, `c`, `k` and `ε` only. -/
def LowerSqueeze : Prop :=
  ∀ (m : ℕ) (c k ε : ℝ), 0 ≤ c → 0 ≤ k → 0 < ε → ∃ c' : ℝ, max c 1 ≤ c' ∧
    ∀ t₀ D η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b t : ℝ) (F G : Front → ℝ),
      |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 1 ≤ t → t ≤ t₀ → Rising D F → Rising D G →
      let V := (grow N m a b c' 0).semi t G
      let U := (growBack N m a b (max c 1) k).semi t F
      boxJ N a b (grow N m a b c' 0) [(F, t)] G -
          ε * (∑' h, boxWeight N a b h * (V h * (1 - V h)) +
            Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * (U h * (1 - U h))) - η ≤
        boxJ N a b (grow N m a b c k) [(F, t)] G

/-- A function of the start with values in `[0, 1]` that goes to `0` on the side where the weight of
the starts grows.  For `b < a` low starts are heavy, and the function increases; for `a < b` high
starts are heavy, and it decreases.  For `a = b` there is no such function. -/
def Cut (D a b : ℝ) (X : Front → ℝ) : Prop :=
  b < a ∧ Rising D X ∨ a < b ∧ Rising D fun h ↦ 1 - X h

/-- **Start by start.**  Take the mean of `G` at the time `t`, as a function of the start, for three
rules: with asymmetry `c` and window moves at rate `k`, for the exclusion process with the same `c`,
and for the exclusion process with a larger asymmetry `c'`.  The integral over all starts of the
square of the difference of the first two is at most that of the distance of the last two, up to a
small multiple of the mass `M` of `G`.  Both integrals carry a function `χ` of the start.  So if two
exclusion processes have nearly the same means from most starts, then the rule with window moves has
these means too, from most starts.

`χ` and `G` go to `0` on the side where the weight grows.  Without `χ` the integral on the right
would run over far too many starts: that it is small would not follow from convergence for fixed
starts.  The number `c'` depends on `m`, `c`, `k` and `ε` only. -/
def StartByStart : Prop :=
  ∀ (m : ℕ) (c k ε : ℝ), 0 ≤ c → 0 ≤ k → 0 < ε → ∃ c' : ℝ, c ≤ c' ∧
    ∀ t₀ D η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b t M : ℝ) (χ G : Front → ℝ),
      |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 1 ≤ t → t ≤ t₀ → 0 ≤ M → Cut D a b χ → Cut D a b G →
      ∑' h, ENNReal.ofReal (boxWeight N a b h * G h) ≤ ENNReal.ofReal M →
      ∑' h, boxWeight N a b h * (χ h *
          ((grow N m a b c 0).semi t G h - (grow N m a b c k).semi t G h) ^ 2) ≤
        ∑' h, boxWeight N a b h * (χ h *
          |(grow N m a b c 0).semi t G h - (grow N m a b c' 0).semi t G h|) +
        ε * (Real.exp (cornerRate a b * t) * M) + η

/-- **The rule in which minima rise and nothing else happens fluctuates least**, up to the additive
constant `4`: in equilibrium at slope `0`, in every box, at every time, among all `m`, `c` and `k`.

The principle behind it is known: if two monotone processes have the same invariant law and their
generators are ordered on pairs of increasing functions, then so are the correlations at all times.
For reversible kernels on finite ordered sets this is Proposition 2.4 of J. A. Fill and J. Kahn,
arXiv:1109.6075.  Here it is applied to height functions, in the order of the heights. -/
def LeastSize : Prop :=
  ∀ (N m : ℕ) (c k T : ℝ), 0 < N → 0 ≤ c → 0 ≤ k → 0 ≤ T →
    boxSize N (grow N m 0 0 0 0) T - 4 ≤ boxSize N (grow N m 0 0 c k) T

/-- The lower bound for the totally asymmetric exclusion process in equilibrium at density `1/2`.
This is a known theorem: it follows from the limit law of P. L. Ferrari and H. Spohn,
arXiv:math-ph/0504041, Theorem 1.2.  For the passage time of the corner growth model in equilibrium,
M. Balázs, E. Cator and T. Seppäläinen, arXiv:math/0603306, Theorem 2.1, prove a lower bound of the
same order for the variance, by couplings. -/
def TasepFromBelow : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℕ,
    κ * T ^ (1 / 3 : ℝ) ≤ boxSize N (grow N m 0 0 0 0) T

/-- **The size of the fluctuations from below, for every rule of the family.**  In equilibrium at
slope `0`, at every large time `T` and in every box that is large enough for `T`, the mean of
`|h_T(0) - T / 2|` is at least `κ * T ^ (1 / 3)`.  The constant `κ` and the time `T₀`
are the same for all `m`, `c` and `k`. -/
def SizeFromBelow : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (m : ℕ) (c k : ℝ), 0 ≤ c → 0 ≤ k →
    κ * T ^ (1 / 3 : ℝ) ≤ boxSize N (grow N m 0 0 c k) T

/-- **The size of the fluctuations from above, for every rule of the family.**  In equilibrium at
slope `0`, in every box that is large enough for `T`, the mean of `|h_T(0) - T / 2|` is at most a
constant times `T ^ (1 / 3)`.  The constant depends on `m`, `c` and `k`. -/
def SizeOfGrowth : Prop :=
  ∀ (m : ℕ) (c k : ℝ), 0 ≤ c → 0 ≤ k → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    boxSize N (grow N m 0 0 c k) T ≤ C * T ^ (1 / 3 : ℝ)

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
  ∀ (m n : ℕ) (c k ε a b Q : ℝ), 0 ≤ c → 0 ≤ k → 0 < ε → a ≠ b → 1 ≤ Q →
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
def FewSites (G : Front → ℝ) : Prop :=
  (∃ M, ∀ h, |G h| ≤ M) ∧
    ∃ A : Finset ℤ, ∀ h g : Front, (∀ x ∈ A, h x = g x) → G h = G g

/-- `X t` is a process on the line that grows by the rule with the rates `1 + c`, `c`, `k`, from the
fixed start `h₀`: its heights are right continuous in time, and for every bounded function `G` of
finitely many heights `G (X t) - ∫ (generator of G) (X s) ds` is a martingale. -/
structure GrowsFrom {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ) (c k : ℝ) (h₀ : Front)
    (X : ℝ≥0 → Ω → Front) : Prop where
  prob : IsProbabilityMeasure P
  measurable : ∀ t, Measurable (X t)
  start : ∀ᵐ ω ∂P, X 0 ω = h₀
  right : ∀ ω t (x : ℤ), ∀ᶠ s in 𝓝[>] t, X s ω x = X t ω x
  martingale : ∀ G : Front → ℝ, FewSites G → ∀ s t : ℝ≥0, s ≤ t → ∀ (l : List ((Front → ℝ) × ℝ≥0)),
    (∀ g ∈ l, FewSites g.1 ∧ g.2 ≤ s) →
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

end FiniteRangeExclusion.Growth
