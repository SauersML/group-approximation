import GroupApproximation.Dye.Statement
import Mathlib.Analysis.Convex.Function

/-!
# Cheap steps do not add up: the statement

`φ`-integrable orbit equivalence is not transitive: for every unbounded rate `φ` there are ergodic
transformations `Q` and `T` such that the `2`-adic odometer and `Q` are `φ`-integrably orbit
equivalent, `Q` and `T` are so too, but the odometer and `T` are not.

A *rate* is a concave nondecreasing function `φ : [0, ∞) → [0, ∞)` with `φ 0 = 0` and `φ t / t → 0`,
for example `t ↦ t ^ p` with `0 < p < 1`.  For `φ t = t` the situation is different: by a theorem of
Belinskaya, two ergodic transformations that are integrably orbit equivalent are isomorphic, or one
is isomorphic to the inverse of the other.

This is part of a stronger statement, in which `Q` is `φ`-integrably orbit equivalent to every
odometer and `T` to none, and both have entropy zero.  Here only the `2`-adic odometer occurs, and
nothing is said about entropy.
-/

open Filter MeasureTheory
open scoped NNReal Topology

namespace NoQuantitativeDye

/-- A concave nondecreasing function `φ` with `φ 0 = 0` that grows more slowly than `t`. -/
structure IsRate (φ : ℝ≥0 → ℝ≥0) : Prop where
  concaveOn : ConcaveOn ℝ≥0 Set.univ φ
  mono : Monotone φ
  map_zero : φ 0 = 0
  tendsto_div : Tendsto (fun t ↦ φ t / t) atTop (𝓝 0)

/-- **Cheap steps do not add up.**  For every unbounded rate `φ` there are ergodic transformations
`Q` and `T` of the `2`-adic integers such that the odometer and `Q` are `φ`-integrably orbit
equivalent, `Q` and `T` are `φ`-integrably orbit equivalent, and the odometer and `T` are not. -/
def CheapStepsDoNotAddUp : Prop :=
  ∀ φ : ℝ≥0 → ℝ≥0, IsRate φ → ¬ BddAbove (Set.range φ) →
    ∃ Q T : ℤ_[2] ≃ᵐ ℤ_[2], Ergodic Q haar ∧ Ergodic T haar ∧
      IntegrablyOrbitEquivalent φ haar odometer haar Q ∧
      IntegrablyOrbitEquivalent φ haar Q haar T ∧
      ¬ IntegrablyOrbitEquivalent φ haar odometer haar T

end NoQuantitativeDye
