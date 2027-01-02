/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# From increasing test functions to laws: statements

A growing height function is looked at at finitely many times `j : J` and finitely many places
`s : S`.  After centring and rescaling this is a random point of `J × S → ℝ`.  Its law depends on a
parameter `T`, the time, which runs along a filter.  The order of heights gives information on
products of *increasing* functions, one for each time, integrated over all heights of the start.
This file says how the law itself is recovered from them.  Two rules of growth are compared, one of
which is known to converge, so no limit has to be computed.

* `BumpsFromTests`: if two families of measures agree in the limit on products of increasing test
  functions, they agree in the limit on products of smooth functions with compact support.
* `LawOfFixedStart`: if moreover the measures are the laws for a fixed start and one family
  converges in law, then the other one converges to the same limit.
* `LawFromBumps`: if this holds for the two measures that come from spreading the start over all
  heights, and one of the two laws converges, then the other one converges to the same limit.
* `LawFromTests`: both steps together, for increasing or for decreasing test functions.
* `LatticeSpreads`: the heights of the start run through the even numbers, on some scale and with a
  weight; this is a way of spreading the start as it is needed above.
* `LawFromLattice`: the result in this case, with sums over the even heights of the start.
* `MeansOfRandomStarts`: what holds along all convergent fixed starts holds in the mean over a tight
  family of random starts.
* `LawOfPaths`: from finitely many places to random continuous functions, uniformly on compact sets,
  if for each single time the increments have the same law under both rules.
* `LawWithDensity`: a bounded continuous density may be put in.

They are proved in the other files of this folder.  Nothing here is specific to growth.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace FiniteRangeExclusion.Growth.Law

/-! ### Test functions -/

/-- An increasing Lipschitz function of finitely many heights with values in `[0, 1]`, equal to `1`
if all heights are large and to `0` if all of them are very negative. -/
structure IsTest {S : Type} [Fintype S] (F : (S → ℝ) → ℝ) : Prop where
  mono : Monotone F
  nonneg : ∀ z, 0 ≤ F z
  le_one : ∀ z, F z ≤ 1
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L F
  ends : ∃ K : ℝ, (∀ z, (∀ s, K ≤ z s) → F z = 1) ∧ ∀ z, (∀ s, z s ≤ -K) → F z = 0

/-- The increasing test functions. -/
def tests (S : Type) [Fintype S] : Set ((S → ℝ) → ℝ) :=
  {F | IsTest F}

/-- The decreasing test functions `1 - F`. -/
def cotests (S : Type) [Fintype S] : Set ((S → ℝ) → ℝ) :=
  {F | IsTest fun z ↦ 1 - F z}

/-- The smooth functions with compact support. -/
def bumps (S : Type) [Fintype S] : Set ((S → ℝ) → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}

/-- The product of functions `F j`, each of the heights at time `j`. -/
def several {J S : Type} [Fintype J] (F : J → (S → ℝ) → ℝ) (z : J × S → ℝ) : ℝ :=
  ∏ j, F j fun s ↦ z (j, s)

/-! ### Two families of measures that agree in the limit -/

/-- `M T` and `M' T` agree in the limit on products of functions from the class `𝒞`.  A reference
function `a T` is subtracted first, since the products alone need not be integrable. -/
def Agree {Θ J S : Type} [Fintype J] (l : Filter Θ) (𝒞 : Set ((S → ℝ) → ℝ))
    (a : Θ → (J × S → ℝ) → ℝ) (M M' : Θ → Measure (J × S → ℝ)) : Prop :=
  ∀ F : J → (S → ℝ) → ℝ, (∀ j, F j ∈ 𝒞) →
    (∀ᶠ T in l, Integrable (fun z ↦ several F z - a T z) (M T) ∧
      Integrable (fun z ↦ several F z - a T z) (M' T)) ∧
    Tendsto (fun T ↦ ∫ z, (several F z - a T z) ∂M T - ∫ z, (several F z - a T z) ∂M' T) l (𝓝 0)

/-- If the class consists of increasing test functions, or of decreasing ones, then the two families
agree in the limit on products of smooth functions with compact support. -/
def BumpsFromTests : Prop :=
  ∀ ⦃Θ J S : Type⦄ [Fintype J] [Nonempty J] [Fintype S] [Nonempty S] ⦃l : Filter Θ⦄
    ⦃𝒞 : Set ((S → ℝ) → ℝ)⦄ ⦃a : Θ → (J × S → ℝ) → ℝ⦄ ⦃M M' : Θ → Measure (J × S → ℝ)⦄,
    tests S ⊆ 𝒞 ∨ cotests S ⊆ 𝒞 → Agree l 𝒞 a M M' → Agree l (bumps S) (fun _ _ ↦ 0) M M'

/-- **For a fixed start.**  If two families of laws agree in the limit on products of increasing
test functions, or of decreasing ones, and one of them converges in law, then the other one
converges in law to the same limit. -/
def LawOfFixedStart : Prop :=
  ∀ ⦃Θ J S : Type⦄ [Fintype J] [Nonempty J] [Fintype S] [Nonempty S] ⦃l : Filter Θ⦄
    ⦃𝒞 : Set ((S → ℝ) → ℝ)⦄ ⦃a : Θ → (J × S → ℝ) → ℝ⦄
    ⦃P P' : Θ → ProbabilityMeasure (J × S → ℝ)⦄ ⦃Q : ProbabilityMeasure (J × S → ℝ)⦄,
    tests S ⊆ 𝒞 ∨ cotests S ⊆ 𝒞 →
    Agree l 𝒞 a (fun T ↦ (P T : Measure (J × S → ℝ))) (fun T ↦ (P' T : Measure (J × S → ℝ))) →
    Tendsto P' l (𝓝 Q) → Tendsto P l (𝓝 Q)

/-! ### Spreading the start over all heights -/

/-- The law of all heights if the law `P` of the heights for the start at `0` is moved up or down by
an independent amount with the (in general infinite) law `ν`. -/
noncomputable def spread {J S : Type} (ν : Measure ℝ) (P : Measure (J × S → ℝ)) :
    Measure (J × S → ℝ) :=
  (ν.prod P).map fun q i ↦ q.1 + q.2 i

/-- What is needed of `ν T`: it is finite on compact sets, and near `0` it does not disappear. -/
structure Spreads {Θ : Type} (l : Filter Θ) (ν : Θ → Measure ℝ) : Prop where
  finite : ∀ᶠ T in l, IsLocallyFiniteMeasure (ν T)
  mass : ∀ r > 0, ∃ b > 0, ∀ᶠ T in l, b ≤ (ν T).real (Icc (-r) r)

/-- **Start at height `0`.**  If the height at the time `j₀` and the place `s₀` is `0` under `P T`
and `P' T`, if the two measures that arise by spreading agree in the limit on products of smooth
functions with compact support, and if `P' T` converges in law, then `P T` converges in law to the
same limit. -/
def LawFromBumps : Prop :=
  ∀ ⦃Θ J S : Type⦄ [Fintype J] [Fintype S] ⦃l : Filter Θ⦄ ⦃ν : Θ → Measure ℝ⦄
    ⦃P P' : Θ → ProbabilityMeasure (J × S → ℝ)⦄ ⦃Q : ProbabilityMeasure (J × S → ℝ)⦄
    ⦃j₀ : J⦄ ⦃s₀ : S⦄, Spreads l ν →
    (∀ᶠ T in l, (∀ᵐ z ∂(P T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) ∧
      ∀ᵐ z ∂(P' T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) →
    Agree l (bumps S) (fun _ _ ↦ 0) (fun T ↦ spread (ν T) (P T : Measure (J × S → ℝ)))
      (fun T ↦ spread (ν T) (P' T : Measure (J × S → ℝ))) →
    Tendsto P' l (𝓝 Q) → Tendsto P l (𝓝 Q)

/-- **From test functions to the law.**  The same with increasing test functions, or with decreasing
ones, in the place of smooth functions with compact support. -/
def LawFromTests : Prop :=
  ∀ ⦃Θ J S : Type⦄ [Fintype J] [Fintype S] ⦃l : Filter Θ⦄ ⦃ν : Θ → Measure ℝ⦄
    ⦃P P' : Θ → ProbabilityMeasure (J × S → ℝ)⦄ ⦃Q : ProbabilityMeasure (J × S → ℝ)⦄
    ⦃j₀ : J⦄ ⦃s₀ : S⦄ ⦃𝒞 : Set ((S → ℝ) → ℝ)⦄ ⦃a : Θ → (J × S → ℝ) → ℝ⦄, Spreads l ν →
    (∀ᶠ T in l, (∀ᵐ z ∂(P T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) ∧
      ∀ᵐ z ∂(P' T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) →
    tests S ⊆ 𝒞 ∨ cotests S ⊆ 𝒞 →
    Agree l 𝒞 a (fun T ↦ spread (ν T) (P T : Measure (J × S → ℝ)))
      (fun T ↦ spread (ν T) (P' T : Measure (J × S → ℝ))) →
    Tendsto P' l (𝓝 Q) → Tendsto P l (𝓝 Q)

/-- Every even height `2 * k` has the mass `ε * w (ε * (2 * k))` and sits at `ε * (2 * k)`. -/
noncomputable def lattice (ε : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℤ ↦ ENNReal.ofReal (ε * w (ε * (2 * k))) • Measure.dirac (ε * (2 * k))

/-- The even heights with a continuous positive weight, on any scale, spread the start as it is
needed. -/
def LatticeSpreads : Prop :=
  ∀ ⦃Θ : Type⦄ ⦃l : Filter Θ⦄ ⦃ε : Θ → ℝ⦄ ⦃w : ℝ → ℝ⦄, (∀ᶠ T in l, 0 < ε T) →
    Continuous w → (∀ x, 0 < w x) → Spreads l fun T ↦ lattice (ε T) w

/-- The sum over all even heights `2 * u` of the start of a product of test functions minus the
indicator of a start at least `0`, times the scale `ε`.  The numbers `z i` are the rescaled heights
for the start at height `0`. -/
noncomputable def latticeSum {J S : Type} [Fintype J] (F : J → (S → ℝ) → ℝ) (ε : ℝ)
    (z : J × S → ℝ) : ℝ :=
  ε * ∑' u : ℤ, (several F (fun i ↦ ε * (2 * u) + z i) - if 0 ≤ u then 1 else 0)

/-- **From sums over all even starts to the law.**  Two families of laws of rescaled heights, on the
scale `ε T`, both for the start at height `0` and with finite first moments.  If the means of the
sums `latticeSum F` agree in the limit for all increasing test functions, and `P' T` converges in
law, then `P T` converges in law to the same limit. -/
def LawFromLattice : Prop :=
  ∀ ⦃Θ J S : Type⦄ [Fintype J] [Fintype S] ⦃l : Filter Θ⦄ ⦃ε : Θ → ℝ⦄
    ⦃P P' : Θ → ProbabilityMeasure (J × S → ℝ)⦄ ⦃Q : ProbabilityMeasure (J × S → ℝ)⦄
    ⦃j₀ : J⦄ ⦃s₀ : S⦄, (∀ᶠ T in l, 0 < ε T) →
    (∀ᶠ T in l, (∀ᵐ z ∂(P T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) ∧
      ∀ᵐ z ∂(P' T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) →
    (∀ᶠ T in l, Integrable (fun z ↦ ‖z‖) (P T : Measure (J × S → ℝ)) ∧
      Integrable (fun z ↦ ‖z‖) (P' T : Measure (J × S → ℝ))) →
    (∀ F : J → (S → ℝ) → ℝ, (∀ j, IsTest (F j)) →
      Tendsto (fun T ↦ ∫ z, latticeSum F (ε T) z ∂(P T : Measure (J × S → ℝ)) -
        ∫ z, latticeSum F (ε T) z ∂(P' T : Measure (J × S → ℝ))) l (𝓝 0)) →
    Tendsto P' l (𝓝 Q) → Tendsto P l (𝓝 Q)

/-! ### Random starts -/

/-- **From fixed starts to random starts.**  `E n` is the set of starts on the `n`-th scale, `ι n v`
is the rescaled start, a point of a space `X`, and `D n v` is a number that depends on the start
`v`, for instance the difference of two means.  Suppose that `D` tends to `0` along all fixed starts
that converge after rescaling and stay in one of the compact sets `K ∈ 𝒦`.  Let the start `v` have
the weight `p n v`.  If the weights have bounded sums and are tight, with compact sets from `𝒦`,
then the sum of `|D|` with these weights tends to `0`.  The class `𝒦` makes room for a bound of the
growth of the starts. -/
def MeansOfRandomStarts : Prop :=
  ∀ ⦃X : Type⦄ [TopologicalSpace X] [FirstCountableTopology X] ⦃E : ℕ → Type⦄ (ι : ∀ n, E n → X)
    (D p : ∀ n, E n → ℝ) (𝒦 : Set (Set X)) (C B : ℝ),
    (∀ n v, |D n v| ≤ C) → (∀ n v, 0 ≤ p n v) → (∀ n, Summable (p n)) →
    (∀ᶠ n in atTop, ∑' v, p n v ≤ B) → (∀ K ∈ 𝒦, IsCompact K) →
    (∀ K ∈ 𝒦, ∀ (φ : ℕ → ℕ) (v : ∀ i, E (φ i)) (f : X), StrictMono φ →
      (∀ i, ι (φ i) (v i) ∈ K) → Tendsto (fun i ↦ ι (φ i) (v i)) atTop (𝓝 f) →
        Tendsto (fun i ↦ D (φ i) (v i)) atTop (𝓝 0)) →
    (∀ ε > 0, ∃ K ∈ 𝒦, ∀ᶠ n in atTop, ∑' v, {v | ι n v ∉ K}.indicator (p n) v ≤ ε) →
    Tendsto (fun n ↦ ∑' v, p n v * |D n v|) atTop (𝓝 0)

/-! ### Random continuous functions, and densities -/

/-- **Uniformly on compact sets.**  `P T` and `P' T` are laws of finitely many random continuous
functions on the line, one for each time.  Let `P' T` converge in law, for uniform convergence on
compact sets.  If for each single time the increments have the same law under `P T` and `P' T`, and
if under `P T` the values at finitely many places converge in law to those of the limit, then `P T`
converges in law to the same limit, again for uniform convergence on compact sets. -/
def LawOfPaths : Prop :=
  ∀ ⦃Θ J : Type⦄ [Fintype J] [MeasurableSpace C(ℝ, ℝ)] [BorelSpace C(ℝ, ℝ)] ⦃l : Filter Θ⦄
    [l.IsCountablyGenerated] ⦃P P' : Θ → ProbabilityMeasure (J → C(ℝ, ℝ))⦄
    ⦃Q : ProbabilityMeasure (J → C(ℝ, ℝ))⦄, Tendsto P' l (𝓝 Q) →
    (∀ᶠ T in l, ∀ j,
      (P T : Measure (J → C(ℝ, ℝ))).map (fun h ↦ h j - ContinuousMap.const ℝ (h j 0)) =
        (P' T : Measure (J → C(ℝ, ℝ))).map (fun h ↦ h j - ContinuousMap.const ℝ (h j 0))) →
    (∀ (S : Finset ℝ) (φ : (J × S → ℝ) →ᵇ ℝ),
      Tendsto (fun T ↦ ∫ h, φ (fun i ↦ h i.1 i.2) ∂(P T : Measure (J → C(ℝ, ℝ)))) l
        (𝓝 (∫ h, φ (fun i ↦ h i.1 i.2) ∂(Q : Measure (J → C(ℝ, ℝ)))))) →
    Tendsto P l (𝓝 Q)

/-- **Densities.**  If `P T` converges in law to `Q`, then the means for the laws with the bounded
continuous density `ρ` converge as well. -/
def LawWithDensity : Prop :=
  ∀ ⦃Θ X : Type⦄ [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] ⦃l : Filter Θ⦄
    ⦃P : Θ → ProbabilityMeasure X⦄ ⦃Q : ProbabilityMeasure X⦄ (ρ φ : X →ᵇ ℝ),
    Tendsto P l (𝓝 Q) → ∫ x, ρ x ∂(Q : Measure X) ≠ 0 →
    Tendsto (fun T ↦ (∫ x, ρ x * φ x ∂(P T : Measure X)) / ∫ x, ρ x ∂(P T : Measure X)) l
      (𝓝 ((∫ x, ρ x * φ x ∂(Q : Measure X)) / ∫ x, ρ x ∂(Q : Measure X)))

end FiniteRangeExclusion.Growth.Law
