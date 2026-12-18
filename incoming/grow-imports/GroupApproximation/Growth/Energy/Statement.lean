import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GroupApproximation.Growth.Rings.Defs

/-!
# Energy of a growing surface: definitions and statements

A rule is given by finitely many Poisson clocks (`Rings`), `R.semi t G x` is the mean of `G` at time
`t` from the start `x`.  The weights `μ` on the states are multiplied by `exp (lam * t)` under the
rule (`GrowsAt`); `lam = 0` is an invariant measure.  Among the clocks are flips of local extrema
(`HasFlips`): minima rise at rate `p`, maxima fall at rate `q`.  For `G` with values in `[0, 1]` the
energy `∑ y, ∑ x, μ x * (G (flip y x) - G x) ^ 2` is paid for by the end value:

* `EnergyBound`: `(p + q) * ∫ exp (lam * (T - s)) * energy (G at time s) ds` over `0 ≤ s ≤ T` is at
  most `2 * ∑ x, μ x * (g - g ^ 2) x`, `g` the function `G` at time `T`.
* `EnergyBoundSeveral`: the same for a product of functions at several times, on one interval
  between two times, with the end value bounded by a sum of terms with one function each (`cost`).
* `CostFlat`, `CostTilted`: the bound of `cost` for a function of finitely many heights, for weights
  that do not change, or are multiplied by `exp (-2 * θ)`, when all heights are raised by 2.
* `ExactMoments`, `Reversal`: what is needed to compare the process with its time reversal.

Nothing about order, monotone functions or the kind of the other clocks is used.  The proofs are in
the other files of this folder.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace GroupApproximation.Growth.Energy

variable {Ω I ι J : Type*} [Fintype I] [Fintype ι]

/-! ### The weights and the flips -/

/-- The sum of `f ≥ 0` with the weights `μ ≥ 0`, possibly infinite. -/
noncomputable def mass (μ f : Ω → ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (μ x * f x)

/-- Under the rule the weights `μ` are multiplied by `exp (lam * t)` in time `t`.  In terms of the
clocks: what flows into `y` when a clock rings, rings that change nothing included, is
`(lam + total rate) * μ y`. -/
structure GrowsAt (R : Rings Ω I) (μ : Ω → ℝ) (lam : ℝ) : Prop where
  rates : R.Nonneg
  nonneg : ∀ x, 0 ≤ μ x
  add_nonneg : 0 ≤ lam + R.total
  inflow : ∀ y, HasSum (fun x ↦ μ x * R.jump x y) ((lam + R.total) * μ y)

open Classical in
/-- `flip y` turns a local extremum at `y` round and does nothing else, `low y x` says that `x` has a
local minimum at `y`.  Flips keep the weights, and the clocks raise minima at rate at least `p` and
lower maxima at rate at least `q`, in the sense of the energy. -/
structure HasFlips (R : Rings Ω I) (μ : Ω → ℝ) (flip : ι → Ω → Ω) (low : ι → Ω → Prop)
    (p q : ℝ) : Prop where
  up_nonneg : 0 ≤ p
  down_nonneg : 0 ≤ q
  flip_flip : ∀ y x, flip y (flip y x) = x
  weight : ∀ y x, μ (flip y x) = μ x
  low_flip : ∀ y x, low y x → ¬ low y (flip y x)
  eq_self : ∀ y x, ¬ low y x → ¬ low y (flip y x) → flip y x = x
  le_rings : ∀ (G : Ω → ℝ) (x : Ω),
    p * (∑ y, if low y x then (G (flip y x) - G x) ^ 2 else 0) +
      q * (∑ y, if low y (flip y x) then (G (flip y x) - G x) ^ 2 else 0) ≤
    ∑ i, R.rate i * (G (R.move i x) - G x) ^ 2

/-- The energy of `G` in the flips.  `(G (flip y x) - G x) ^ 2` is `(D_y G) ^ 2`. -/
noncomputable def energy (μ : Ω → ℝ) (flip : ι → Ω → Ω) (G : Ω → ℝ) : ℝ≥0∞ :=
  ∑ y, mass μ fun x ↦ (G (flip y x) - G x) ^ 2

/-- **Energy is paid for by the end value.** -/
def EnergyBound (R : Rings Ω I) (μ : Ω → ℝ) (lam : ℝ) (flip : ι → Ω → Ω) (p q : ℝ) : Prop :=
  ∀ G : Ω → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ 1) → ∀ T, 0 ≤ T →
    ENNReal.ofReal (p + q) * ∫⁻ s in Set.Icc 0 T,
      ENNReal.ofReal (Real.exp (lam * (T - s))) * energy μ flip (R.semi s G) ≤
    2 * mass μ fun x ↦ R.semi T G x - R.semi T G x ^ 2

/-! ### The end value, for one time and for several times -/

/-- The distance of `G` at time `t` from a number `α x ∈ {0, 1}` that is known at the start. -/
noncomputable def cost (R : Rings Ω I) (μ α : Ω → ℝ) (t : ℝ) (G : Ω → ℝ) : ℝ≥0∞ :=
  mass μ fun x ↦ R.semi t (fun y ↦ |G y - α x|) x

/-- `H₁ * e^(t₁ R) (H₂ * e^(t₂ R) (... G))`: the mean of a product of functions, each at its own time,
as a function of the start. -/
noncomputable def chain (R : Rings Ω I) : List ((Ω → ℝ) × ℝ) → (Ω → ℝ) → Ω → ℝ
  | [], G => G
  | (H, t) :: l, G => fun x ↦ H x * R.semi t (chain R l G) x

/-- The sum of the costs of the single functions, the first of them at time `s`. -/
noncomputable def costs (R : Rings Ω I) (μ α : Ω → ℝ) :
    ℝ → List ((Ω → ℝ) × ℝ) → (Ω → ℝ) → ℝ≥0∞
  | s, [], G => cost R μ α s G
  | s, (H, t) :: l, G => cost R μ α s H + costs R μ α (s + t) l G

/-- **The bound on one interval of length `T` between two times.**  The function at the end of the
interval is `chain R l G`: the first function of the list belongs to this time, the others to later
ones.  For `l = []` there is one function only.  The values of `α` are `0` or `1`. -/
def EnergyBoundSeveral (R : Rings Ω I) (μ : Ω → ℝ) (lam : ℝ) (flip : ι → Ω → Ω) (p q : ℝ) : Prop :=
  ∀ α : Ω → ℝ, (∀ x, α x = 0 ∨ α x = 1) →
    ∀ (T : ℝ) (l : List ((Ω → ℝ) × ℝ)) (G : Ω → ℝ), 0 ≤ T →
      (∀ e ∈ l, 0 ≤ e.2 ∧ ∀ x, 0 ≤ e.1 x ∧ e.1 x ≤ 1) → (∀ x, 0 ≤ G x ∧ G x ≤ 1) →
      ENNReal.ofReal (p + q) * ∫⁻ s in Set.Icc 0 T,
        ENNReal.ofReal (Real.exp (lam * (T - s))) * energy μ flip (R.semi s (chain R l G)) ≤
      2 * costs R μ α T l G

/-! ### Heights -/

/-- `up` raises every height by 2.  It commutes with the rule and multiplies the weights by
`exp (-2 * θ)`. -/
structure Lifts (R : Rings Ω I) (μ : Ω → ℝ) (ht : J → Ω → ℤ) (up : Equiv.Perm Ω) (θ : ℝ) :
    Prop where
  height : ∀ j x, ht j (up x) = ht j x + 2
  weight : ∀ x, μ (up x) = Real.exp (-(2 * θ)) * μ x
  move : ∀ i x, R.move i (up x) = up (R.move i x)

/-- `G` has values in `[0, 1]`, and it is `1` if the heights at `places` are all at least `z + k`,
and `0` if they are all at most `z - k`. -/
structure IsTest (ht : J → Ω → ℤ) (places : Finset J) (z k : ℝ) (G : Ω → ℝ) : Prop where
  bounds : ∀ x, 0 ≤ G x ∧ G x ≤ 1
  one : ∀ x, (∀ j ∈ places, z + k ≤ (ht j x : ℝ)) → G x = 1
  zero : ∀ x, (∀ j ∈ places, (ht j x : ℝ) ≤ z - k) → G x = 0

open Classical in
/-- The indicator that the height `h` is at least `z`. -/
noncomputable def above (h : Ω → ℤ) (z : ℝ) (x : Ω) : ℝ :=
  if z ≤ (h x : ℝ) then 1 else 0

/-- The sum of `f` with the weights `μ` over the starts with height `0` or `1` at the origin; `h` is
the height there.  It is a mean if these weights add up to `1`.  Every state is a lift of exactly one
of these starts. -/
noncomputable def startMean (μ : Ω → ℝ) (h : Ω → ℤ) (f : Ω → ℝ) : ℝ≥0∞ :=
  ∑' x, if h x = 0 ∨ h x = 1 then ENNReal.ofReal (μ x * f x) else 0

/-- The same for `φ (start) (state at time t)`: the sum with the weights `μ` over these starts, and
the mean over the clocks. -/
noncomputable def pathMean (R : Rings Ω I) (μ : Ω → ℝ) (h : Ω → ℤ) (t : ℝ) (φ : Ω → Ω → ℝ) :
    ℝ≥0∞ :=
  ∑' l : List I, ∑' x, if h x = 0 ∨ h x = 1 then
    ENNReal.ofReal (μ x * R.weight t l * φ x (R.run x l)) else 0

/-- **Weights that do not change when all heights are raised.**  `o` is the origin, `z - z₀` the
distance that the surface is expected to travel in time `t`.  The three terms are the width of `G`,
the mean size of the centred displacement at the origin, and the mean of a bound `osc` for the
differences of height between `places` and the origin. -/
def CostFlat (R : Rings Ω I) (μ : Ω → ℝ) (ht : J → Ω → ℤ) (o : J) : Prop :=
  ∀ (places : Finset J) (z z₀ k : ℝ) (G osc : Ω → ℝ), 0 ≤ k → IsTest ht places z k G →
    (∀ x, 0 ≤ osc x) → (∀ x, ∀ j ∈ places, |(ht j x : ℝ) - ht o x| ≤ osc x) →
    ∀ t, 0 ≤ t → cost R μ (above (ht o) z₀) t G ≤
      ENNReal.ofReal (1 + k) * startMean μ (ht o) (fun _ ↦ 1) +
      pathMean R μ (ht o) t (fun x y ↦ |(ht o y : ℝ) - ht o x - (z - z₀)|) +
      pathMean R μ (ht o) t (fun _ y ↦ osc y)

/-- **Weights with a factor `exp (-θ * height)`, `θ ≠ 0`.**  Exponential moments of the heights are
enough, and by `ExactMoments` they are known. -/
def CostTilted (R : Rings Ω I) (μ : Ω → ℝ) (ht : J → Ω → ℤ) (o : J) (θ : ℝ) : Prop :=
  ∀ (places : Finset J) (z z₀ k : ℝ) (G : Ω → ℝ), IsTest ht places z k G →
    ∀ t, 0 ≤ t → cost R μ (above (ht o) z₀) t G ≤
      ENNReal.ofReal (1 + 1 / (2 * |θ|)) *
        (startMean μ (ht o) (fun x ↦ Real.exp (θ * (ht o x - z₀))) +
          ENNReal.ofReal (Real.exp (|θ| * k)) *
            ∑ j ∈ places, pathMean R μ (ht o) t fun _ y ↦ Real.exp (θ * (ht j y - z)))

/-- **Exact moments.**  If `f` is multiplied by `exp (2 * θ)` when all heights are raised by 2, then
its mean is multiplied by `exp (lam * t)` in time `t`.  For `θ = lam = 0` this says that functions of
the shape keep their mean; `f x = exp (θ * ht j x)` gives the exponential moments. -/
def ExactMoments (R : Rings Ω I) (μ : Ω → ℝ) (h : Ω → ℤ) (up : Equiv.Perm Ω) (lam θ : ℝ) : Prop :=
  ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f (up x) = Real.exp (2 * θ) * f x) → ∀ t, 0 ≤ t →
    pathMean R μ h t (fun _ y ↦ f y) = ENNReal.ofReal (Real.exp (lam * t)) * startMean μ h f

open Classical in
/-- `R'` is the rule `R` with the time reversed: the flow from `x` to `y` in time `t` is
`exp (lam * t)` times the flow of `R'` from `y` to `x`. -/
def IsReverse (R : Rings Ω I) {I' : Type*} [Fintype I'] (R' : Rings Ω I') (μ : Ω → ℝ) (lam : ℝ) :
    Prop :=
  ∀ t, 0 ≤ t → ∀ x y, μ x * R.semi t (fun z ↦ if z = y then 1 else 0) x =
    Real.exp (lam * t) * (μ y * R'.semi t (fun z ↦ if z = x then 1 else 0) y)

/-- **Reversal.**  For `φ` with the factor `exp (2 * θ)` when both states are raised by 2, the mean of
`φ (start) (end)` for `R` is `exp (lam * t)` times the mean of `φ (end) (start)` for `R'`.  With
`θ = lam = 0` and `φ x y = |ht o y - ht o x - v * t|`: the centred displacement of `R'`, which goes
down, has the same mean size as that of `R`. -/
def Reversal (R : Rings Ω I) {I' : Type*} [Fintype I'] (R' : Rings Ω I') (μ : Ω → ℝ) (h : Ω → ℤ)
    (up : Equiv.Perm Ω) (lam θ : ℝ) : Prop :=
  ∀ φ : Ω → Ω → ℝ, (∀ x y, 0 ≤ φ x y) → (∀ x y, φ (up x) (up y) = Real.exp (2 * θ) * φ x y) →
    ∀ t, 0 ≤ t → pathMean R μ h t φ =
      ENNReal.ofReal (Real.exp (lam * t)) * pathMean R' μ h t fun x y ↦ φ y x

end GroupApproximation.Growth.Energy
