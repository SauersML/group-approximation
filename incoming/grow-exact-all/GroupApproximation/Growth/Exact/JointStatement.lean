import GroupApproximation.Growth.Law.Statement
import GroupApproximation.Growth.Squeeze.Statement

/-!
# From one height at a time to the joint law: statements

Two growth processes start in the same equilibrium, with height `0` at the origin.  One looks at
finitely many heights of the start and finitely many heights at a later time `T`.  Suppose that the
order of heights gives the first process the larger sum over all starts for every pair of increasing
test functions.  For exclusion processes this is so if the first one is totally asymmetric and the
second one has symmetric jumps in addition.

* `JointFromOneHeight`: if the joint law of the first process converges, and if for the second one
  each *single* difference of a height at the end and a height at the start has the same limit law
  as for the first, then the joint law of the second process converges to the same limit.
* `LimitFromOneHeight`: the same for a family with a parameter `c ≥ 0`, in the form of the
  hypothesis `Squeeze.ExclusionLimit` for one time.

Both are implications.  In the application to exclusion processes three of their hypotheses are
theorems of the literature that are not proved here:

* the limit of the totally asymmetric process;
* the law of one height for the others: A. Aggarwal, *Current fluctuations of the stationary ASEP
  and six-vertex model*, Duke Math. J. 167 (2018), Theorem 1.4;
* bounded second moments: M. Balázs, T. Seppäläinen, *Order of current variance and diffusivity in
  the asymmetric simple exclusion process*, Ann. of Math. 171 (2010), Corollary 2.3.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

namespace GroupApproximation.Growth.Exact

/-- The heights at finitely many places `S`: `z (0, s)` at the start, `z (1, s)` at the end. -/
abbrev Heights (S : Type) : Type :=
  Fin 2 × S → ℝ

/-- **The law of one height at a time decides the joint law.**  `P₀ T` and `P T` are the laws of the
rescaled heights for two processes, `ε T` is the unit of height.  Assume, for large `T`:

* the start has height `0` at the place `s₀`, and the same mean heights for both processes;
* the second moments are bounded;
* for increasing test functions `P T` gives at most the sum over all starts that `P₀ T` gives.

If `P₀ T` converges in law to `Q`, and under `P T` every difference `z (1, s') - z (0, s)` converges
in law to the same difference under `Q`, then `P T` converges in law to `Q`. -/
def JointFromOneHeight : Prop :=
  ∀ ⦃Θ S : Type⦄ [Fintype S] ⦃l : Filter Θ⦄ ⦃ε : Θ → ℝ⦄
    ⦃P₀ P : Θ → ProbabilityMeasure (Heights S)⦄ ⦃Q : ProbabilityMeasure (Heights S)⦄
    ⦃s₀ : S⦄ ⦃M : ℝ⦄, (∀ᶠ T in l, 0 < ε T) → Tendsto ε l (𝓝 0) →
    (∀ᶠ T in l, (∀ᵐ z ∂(P₀ T : Measure (Heights S)), z (0, s₀) = 0) ∧
      ∀ᵐ z ∂(P T : Measure (Heights S)), z (0, s₀) = 0) →
    (∀ᶠ T in l, ∀ s, ∫ z, z (0, s) ∂(P₀ T : Measure (Heights S)) =
      ∫ z, z (0, s) ∂(P T : Measure (Heights S))) →
    (∀ᶠ T in l,
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(P₀ T : Measure (Heights S)) ≤ ENNReal.ofReal M ∧
        ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(P T : Measure (Heights S)) ≤ ENNReal.ofReal M) →
    (∀ᶠ T in l, ∀ F : Fin 2 → (S → ℝ) → ℝ, (∀ j, Law.IsTest (F j)) →
      ∫ z, Law.latticeSum F (ε T) z ∂(P T : Measure (Heights S)) ≤
        ∫ z, Law.latticeSum F (ε T) z ∂(P₀ T : Measure (Heights S))) →
    (∀ (s s' : S) (φ : ℝ →ᵇ ℝ),
      Tendsto (fun T ↦ ∫ z, φ (z (1, s') - z (0, s)) ∂(P T : Measure (Heights S))) l
        (𝓝 (∫ z, φ (z (1, s') - z (0, s)) ∂(Q : Measure (Heights S))))) →
    Tendsto P₀ l (𝓝 Q) → Tendsto P l (𝓝 Q)

/-- **The same for a parameter `c ≥ 0`**, with heights on the scale `T ^ (1/3)`.  In the application
`law c T` belongs to the exclusion process with rates `1 + c` and `c` in equilibrium.  If the joint
law converges for `c = 0`, and the law of every single difference of heights has the same limit for
all `c ≥ 0`, then the hypothesis `Squeeze.ExclusionLimit` holds for the start and one later time.
The bound on the second moments, which is part of `ExclusionLimit`, is assumed here. -/
def LimitFromOneHeight : Prop :=
  ∀ ⦃S : Type⦄ [Fintype S] ⦃law : ℝ → ℝ → ProbabilityMeasure (Heights S)⦄
    ⦃ν : ProbabilityMeasure (Heights S)⦄ ⦃s₀ : S⦄,
    (∀ c, 0 ≤ c → ∀ᶠ T in atTop, ∀ᵐ z ∂(law c T : Measure (Heights S)), z (0, s₀) = 0) →
    (∀ c, 0 ≤ c → ∀ᶠ T in atTop, ∀ s, ∫ z, z (0, s) ∂(law c T : Measure (Heights S)) =
      ∫ z, z (0, s) ∂(law 0 T : Measure (Heights S))) →
    (∀ c, 0 ≤ c → ∃ M : ℝ, ∀ᶠ T in atTop,
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(law c T : Measure (Heights S)) ≤ ENNReal.ofReal M) →
    (∀ c, 0 ≤ c → ∀ᶠ T in atTop, ∀ F : Fin 2 → (S → ℝ) → ℝ, (∀ j, Law.IsTest (F j)) →
      ∫ z, Law.latticeSum F (T ^ (-(1 / 3) : ℝ)) z ∂(law c T : Measure (Heights S)) ≤
        ∫ z, Law.latticeSum F (T ^ (-(1 / 3) : ℝ)) z ∂(law 0 T : Measure (Heights S))) →
    (∀ c, 0 ≤ c → ∀ (s s' : S) (φ : ℝ →ᵇ ℝ),
      Tendsto (fun T ↦ ∫ z, φ (z (1, s') - z (0, s)) ∂(law c T : Measure (Heights S))) atTop
        (𝓝 (∫ z, φ (z (1, s') - z (0, s)) ∂(ν : Measure (Heights S))))) →
    Tendsto (law 0) atTop (𝓝 ν) → Squeeze.ExclusionLimit law ν

end GroupApproximation.Growth.Exact
