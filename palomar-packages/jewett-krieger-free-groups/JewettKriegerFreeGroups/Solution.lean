/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.CircleExample
public import JewettKriegerFreeGroups.Main

/-!
# The Jewett-Krieger theorem fails for free groups

The three theorems of the file `Challenge`. The proofs, by file:

* `Models`, `Averages`, `Necessary`: the condition that every action with a uniquely ergodic model
  satisfies. Averages of continuous functions over almost invariant sets converge to the integral.
* `Fixed`, `Generators`, `CircleExample`: an element that acts trivially on almost invariant sets
  acts trivially, and the example on the circle that violates this.
* `PingPong`, `Torus`: infinitely many matrices generate a free group, and two of them act on a
  torus with a spectral gap; both by ping-pong with integer vectors.
* `Links`, `Action`, `Main`: copies of the torus, linked by small sets, form the essentially free
  example. On far levels it looks like the torus, and the spectral gap contradicts the condition.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology TopologicalSpace
open scoped Pointwise symmDiff

namespace JewettKriegerFreeGroups

universe u v w

/-- **The Jewett-Krieger theorem fails for free groups, also for free actions.** Every countable
free group on at least two generators has an ergodic and essentially free measure-preserving action
on a standard probability space that has no uniquely ergodic topological model, not even on a
compact Hausdorff space that is not metrizable. -/
theorem exists_free_ergodic_action_without_model (S : Type u) [Countable S] [Nontrivial S] :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (_ : MulAction (FreeGroup S) X) (_ : MeasurableConstSMul (FreeGroup S) X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      ErgodicSMul (FreeGroup S) X μ ∧ EssentiallyFree (FreeGroup S) μ ∧
      ¬HasUniquelyErgodicModel.{u, v, 0} (FreeGroup S) μ ∧
      ¬HasUniquelyErgodicCompactModel.{u, v, 0} (FreeGroup S) μ :=
  let ⟨A, M, h⟩ := exists_free_action.{u, v} S
  ⟨Space, inferInstance, inferInstance, A, M, mu, inferInstance, h⟩

/-- **The short answer to the question as printed: no, for every free group on at least two
generators.** Such a group has an ergodic action on the circle `ℝ/ℤ` with its Haar probability
measure that has no uniquely ergodic topological model. One generator acts by the rotation by `√2`,
a second one moves each point by `0` or by `1/2`, and all others act trivially. This action is not
essentially free, because the square of the second one acts trivially. -/
theorem exists_circle_action_without_model (S : Type u) [Nontrivial S] :
    ∃ (a b : S) (_ : MulAction (FreeGroup S) UnitAddCircle)
      (_ : MeasurableConstSMul (FreeGroup S) UnitAddCircle), a ≠ b ∧
      (∀ x : UnitAddCircle, FreeGroup.of a • x = x ∨
        FreeGroup.of a • x = x + ((1 / 2 : ℝ) : UnitAddCircle)) ∧
      (∀ x : UnitAddCircle, FreeGroup.of b • x = x + ((√2 : ℝ) : UnitAddCircle)) ∧
      (∀ s, s ≠ a → s ≠ b → ∀ x : UnitAddCircle, FreeGroup.of s • x = x) ∧
      ErgodicSMul (FreeGroup S) UnitAddCircle (volume : Measure UnitAddCircle) ∧
      ¬HasUniquelyErgodicModel.{u, v, 0} (FreeGroup S) (volume : Measure UnitAddCircle) ∧
      ¬HasUniquelyErgodicCompactModel.{u, v, 0} (FreeGroup S)
        (volume : Measure UnitAddCircle) :=
  CircleExample.exists_circle_action.{u, v} S

/-- **The reason, for all groups.** If a measure-preserving action of a group on a probability space
has a uniquely ergodic model, on a compact metrizable or only compact Hausdorff space, then it
reappears in its almost invariant parts. -/
theorem reappears_of_hasUniquelyErgodicCompactModel {G : Type u} [Group G] {X : Type w}
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (h : HasUniquelyErgodicCompactModel.{u, v, w} G μ) :
    ReappearsInAlmostInvariantParts G μ :=
  h.reappears

end JewettKriegerFreeGroups
