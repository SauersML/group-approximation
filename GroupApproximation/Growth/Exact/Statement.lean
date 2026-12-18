import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# One height at a time decides the joint law: statements

Two growth processes start from the same measure on height functions, and one looks at finitely
many heights of the start and finitely many heights at a later time.  Suppose that for all
increasing functions `F`, `G` the first process gives `F (start) * G (end)` at least the mean that
the second one gives.  For exclusion processes this holds if the second one has more symmetric
jumps than the first. Then the *whole* joint law of the second process differs from that of the
first by at most a constant times what one sees by looking at one height of the start and one
height of the end at a time.

* `OnePointBound`: this bound, for a fixed time, with an explicit constant.
* `OnePointDecides`: if the one-point differences for a number `K` tend to zero, then the means of
  `f (start) * g (end)` become equal for all Lipschitz `f` and `g` that are zero outside `(-K, K)`.
* `LargeRateDecides`: a quantity that falls in the parameter `c` and has the same limit
  for `c = 0` and along some `c T → ∞` has this limit for every fixed `c`.

So for a start in equilibrium the limit of the exclusion process with any fixed asymmetry follows
from the limit for the totally asymmetric process and from one-point functions.

The measures are not assumed to be finite, because the height of the start is counted.  This is
why a reference function `a`, usually the indicator that a height of the start is nonnegative, is
subtracted.

The way of splitting a function into increasing ones is that of C. M. Newman, *Normal fluctuations
and the FKG inequalities*, Comm. Math. Phys. 74 (1980), for covariances of associated random
variables. Nothing from the literature is assumed.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth.Exact

/-- An increasing Lipschitz function of finitely many heights with values in `[0, 1]`, equal to
`1` if all heights are at least `K` and to `0` if all are at most `-K`. -/
structure Climbs {ι : Type} [Fintype ι] (K : ℝ) (F : (ι → ℝ) → ℝ) : Prop where
  mono : Monotone F
  lipschitz : ∃ C : ℝ≥0, LipschitzWith C F
  nonneg : ∀ z, 0 ≤ F z
  le_one : ∀ z, F z ≤ 1
  top : ∀ z, (∀ i, K ≤ z i) → F z = 1
  bot : ∀ z, (∀ i, z i ≤ -K) → F z = 0

/-- A function with Lipschitz constant `L` in every height that vanishes as soon as one height is
outside `(-K, K)`. -/
structure Bump {ι : Type} [Fintype ι] (K L : ℝ) (f : (ι → ℝ) → ℝ) : Prop where
  lip : ∀ x y, |f x - f y| ≤ L * ∑ i, |x i - y i|
  zero : ∀ x, (∃ i, K ≤ |x i|) → f x = 0

/-- The function of one height that is `0` below `-K`, `1` above `K` and linear in between. -/
noncomputable def ramp (K x : ℝ) : ℝ :=
  (max (-K) (min K x) + K) / (2 * K)

/-- The mean of `F (start) * G (end)`, minus the reference `a`. -/
noncomputable def pairMean {ι κ : Type} (a : (ι → ℝ) × (κ → ℝ) → ℝ)
    (ρ : Measure ((ι → ℝ) × (κ → ℝ))) (F : (ι → ℝ) → ℝ) (G : (κ → ℝ) → ℝ) : ℝ :=
  ∫ p, (F p.1 * G p.2 - a p) ∂ρ

/-- All means of increasing functions exist for `ρ₀` and `ρ₁`, and `ρ₀` gives them the larger
value. -/
structure MoreAligned {ι κ : Type} [Fintype ι] [Fintype κ] (K : ℝ) (a : (ι → ℝ) × (κ → ℝ) → ℝ)
    (ρ₀ ρ₁ : Measure ((ι → ℝ) × (κ → ℝ))) : Prop where
  int₀ : ∀ F G, Climbs K F → Climbs K G → Integrable (fun p ↦ F p.1 * G p.2 - a p) ρ₀
  int₁ : ∀ F G, Climbs K F → Climbs K G → Integrable (fun p ↦ F p.1 * G p.2 - a p) ρ₁
  le : ∀ F G, Climbs K F → Climbs K G → pairMean a ρ₁ F G ≤ pairMean a ρ₀ F G

/-- The sum of the one-point differences: one height of the start, one height of the end. -/
noncomputable def onePoint {ι κ : Type} [Fintype ι] [Fintype κ] (K : ℝ)
    (a : (ι → ℝ) × (κ → ℝ) → ℝ) (ρ₀ ρ₁ : Measure ((ι → ℝ) × (κ → ℝ))) : ℝ :=
  ∑ i, ∑ j, (pairMean a ρ₀ (fun z ↦ ramp K (z i)) (fun z ↦ ramp K (z j)) -
    pairMean a ρ₁ (fun z ↦ ramp K (z i)) (fun z ↦ ramp K (z j)))

/-- **The one-point functions bound the difference of the joint laws.** -/
def OnePointBound : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] ⦃K L M : ℝ⦄
    ⦃a : (ι → ℝ) × (κ → ℝ) → ℝ⦄ ⦃ρ₀ ρ₁ : Measure ((ι → ℝ) × (κ → ℝ))⦄
    ⦃f : (ι → ℝ) → ℝ⦄ ⦃g : (κ → ℝ) → ℝ⦄, 0 < K → 0 < L → 0 < M →
    MoreAligned K a ρ₀ ρ₁ → Bump K L f → Bump K M g →
      |∫ p, f p.1 * g p.2 ∂ρ₀ - ∫ p, f p.1 * g p.2 ∂ρ₁| ≤
        4 * K ^ 2 * L * M * onePoint K a ρ₀ ρ₁

/-- **If the one-point functions agree in the limit, so do the means of `f (start) * g (end)`**, for
all Lipschitz `f` and `g` that are zero outside `(-K, K)`, with the number `K` of the one-point
functions. -/
def OnePointDecides : Prop :=
  ∀ ⦃α ι κ : Type⦄ [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] ⦃l : Filter α⦄ ⦃K L M : ℝ⦄
    ⦃a : α → (ι → ℝ) × (κ → ℝ) → ℝ⦄ ⦃ρ₀ ρ₁ : α → Measure ((ι → ℝ) × (κ → ℝ))⦄
    ⦃f : (ι → ℝ) → ℝ⦄ ⦃g : (κ → ℝ) → ℝ⦄, 0 < K → 0 < L → 0 < M →
    (∀ᶠ t in l, MoreAligned K (a t) (ρ₀ t) (ρ₁ t)) → Bump K L f → Bump K M g →
    Tendsto (fun t ↦ onePoint K (a t) (ρ₀ t) (ρ₁ t)) l (𝓝 0) →
      Tendsto (fun t ↦ ∫ p, f p.1 * g p.2 ∂ρ₀ t - ∫ p, f p.1 * g p.2 ∂ρ₁ t) l (𝓝 0)

/-- **The rate `0` and a slowly growing rate decide all fixed rates.**  `J T c` falls in `c ≥ 0`. -/
def LargeRateDecides : Prop :=
  ∀ ⦃J : ℝ → ℝ → ℝ⦄ ⦃r : ℝ → ℝ⦄ ⦃j : ℝ⦄, (∀ T, AntitoneOn (J T) (Set.Ici 0)) →
    Tendsto r atTop atTop → Tendsto (fun T ↦ J T 0) atTop (𝓝 j) →
    Tendsto (fun T ↦ J T (r T)) atTop (𝓝 j) →
      ∀ c, 0 ≤ c → Tendsto (fun T ↦ J T c) atTop (𝓝 j)

end GroupApproximation.Growth.Exact
