import GroupApproximation.Treeable.Graphs
import GroupApproximation.Treeable.Limit
import GroupApproximation.Treeable.Statement

/-!
# Treeability goes up under weak containment

`treeabilityGoesUp` proves `TreeabilityGoesUp`: if a free action is treeable and weakly contained in
another free action of the same countable group, then the other action is treeable too. This answers
Problem 3.29 of P. J. Burton and A. S. Kechris, *Weak containment of measure preserving group
actions*, arXiv:1611.07921.

The steps are

1. `exists_wordTreeing_of_treeing`: a treeing of a free action is a word treeing;
2. `exists_extension`: the second action has an extension with a word treeing that can be imitated in
   the second action (weak compactness, as in the work of Goldbring, Seward and Tucker-Drob);
3. `stability`: graphs that look like a treeing in a finite window are close to a treeing;
4. `exists_wordTreeing_of_imitates`: a sequence of imitations converges to a word treeing;
5. `treeing_graphOf`: back to graphs.

Finite groups are treated by `exists_wordTreeing_of_finite`.
-/

set_option autoImplicit false

namespace GroupApproximation.Treeable

open MeasureTheory TuckerDrob

/-- An action in the sense of `PMPAction` as an action in the sense of Mathlib. -/
@[reducible]
def mulActionOf {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : PMPAction Γ μ) : MulAction Γ X where
  smul := a.act
  one_smul := a.act_one
  mul_smul := a.act_mul

/-- **Treeability goes up under weak containment.** -/
theorem treeabilityGoesUp : TreeabilityGoesUp := by
  intro Γ _ _ X Y _ _ _ _ μ _ ν _ a b ha hb hK hab
  letI : MulAction Γ X := mulActionOf a
  letI : MulAction Γ Y := mulActionOf b
  have hμ : Invariant Γ μ := a.measurePreserving
  have hν : Invariant Γ ν := b.measurePreserving
  have hrX := measurableEmbedding_embeddingReal X
  have hrY := measurableEmbedding_embeddingReal Y
  have hT : ∃ T : Y → Γ → Prop, IsWordTreeing ν T := by
    rcases finite_or_infinite Γ with hΓ | hΓ
    · exact exists_wordTreeing_of_finite hν.measurable hrY.measurable hrY.injective hb
    · obtain ⟨K, hK⟩ := hK
      obtain ⟨T, hT, -⟩ := exists_wordTreeing_of_treeing hμ hrX.measurable hrX.injective ha
        hK.measurableSet_adj hK.reachable_iff hK.no_cycle
      exact exists_wordTreeing_of_weakIn hμ hν hab hT
  obtain ⟨T, hT⟩ := hT
  obtain ⟨h1, h2, h3⟩ := treeing_graphOf hν hrY.measurable hrY.injective hb hT
  exact ⟨graphOf T, ⟨h1, h2⟩, h3⟩

end GroupApproximation.Treeable
