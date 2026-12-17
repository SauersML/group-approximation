/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TreeableNotStronglyTreeable.Bound
public import TreeableNotStronglyTreeable.Defs
public import TreeableNotStronglyTreeable.Shift

/-!
# A treeable group that is not strongly treeable: the proof

This file proves the statement of `Challenge.lean`. Its definitions are repeated in `Defs.lean`.

**Credits.** The question is Question VI.2 of D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent.
Math. 139 (2000), where it is also proved that treeings have the least cost of all graphings. The method of the lower
bound for the Bernoulli shift is that of OpenAI, *A group without fixed price* (2026).

The reason is a gap in the cost. The group has a free action with a treeing of cost less than `3`, and this action
maps onto the Bernoulli shift. A treeing of the shift would lift to it with the same cost, and would then have the
least cost of all graphings. So it would cost less than `3`, but every graphing of the shift costs at least `3`.

1. `exists_good_treeing` (`GoodAction.lean`): the group acts freely with a treeing of cost less than `3`. The action is
   made by levels, so that each relation of the group determines one step from steps of smaller level.
2. `transfer` (`Transfer.lean`): a graph on a Bernoulli shift gives generators of the groups that belong to finite
   actions, about as many as its cost times the number of points.
3. `models_union_rank` (`FixedPrice/RandomModels.lean`): for random permutations these groups need many generators.
4. `relative_cost` (`Relative.lean`): the cost of an action of an amalgamated product, from the cost of one factor
   relative to the common subgroup.
5. `three_le_wordCost` (`Shift.lean`): from 2, 3 and 4, every graphing of the Bernoulli shift costs at least `3`.
6. `wordCost_le_of_ae` (`Restrict.lean`): a treeing costs at most as much as every other graphing.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace TreeableNotStronglyTreeable

/-- **Gaboriau, Question VI.2.** Yes: there is a finitely presented group `Γ` with a free treeable
action of cost less than `3` on a standard probability space, while the Bernoulli shift of `Γ` is a
free action of cost at least `3` and is not treeable. -/
theorem question_VI_2 :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : Γ → X → X),
      IsAction a μ ∧ IsFree a μ ∧ IsTreeable a μ ∧ cost a μ < 3) ∧
    IsAction (shift Γ) (shiftMeasure Γ) ∧ IsFree (shift Γ) (shiftMeasure Γ) ∧
      ¬ IsTreeable (shift Γ) (shiftMeasure Γ) ∧ 3 ≤ cost (shift Γ) (shiftMeasure Γ) := by
  obtain ⟨N, hN, hb⟩ := exists_blocks
  have hM : 101 * N < 101 * N + 1 := Nat.lt_succ_self _
  exact ⟨Gam N (101 * N + 1), inferInstance, inferInstance, isFinitelyPresented_gam,
    ⟨Wsp N (101 * N + 1), inferInstance, inferInstance, goodMeasure N (101 * N + 1), inferInstance,
      goodAction N (101 * N + 1), goodAction_spec hM⟩,
    isAction_shift _, isFree_shift _, not_isTreeable_shift hN hb hM, three_le_cost_shift hN hb⟩

end TreeableNotStronglyTreeable
