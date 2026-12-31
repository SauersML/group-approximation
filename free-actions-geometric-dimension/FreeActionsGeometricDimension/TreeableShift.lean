/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeActionsGeometricDimension.Bound
public import FreeActionsGeometricDimension.Defs
public import FreeActionsGeometricDimension.Shift

/-!
# A group with a treeable free action whose Bernoulli shift is not treeable

The theorem of the package `treeable-not-strongly-treeable` (Gaboriau, Question VI.2, 2000), with
its proof. The method of the lower bound for the cost of the shift is that of OpenAI, *A group
without fixed price* (2026).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace FreeActionsGeometricDimension

/-- **Gaboriau, Question VI.2.** Yes: there is a finitely presented group `Γ` with a free treeable
action of cost less than `3` on a standard probability space, and this action maps onto the
Bernoulli shift of `Γ`, which is a free action of cost at least `3` and is not treeable. -/
theorem treeable_not_strongly_treeable :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : Γ → X → X),
      IsAction a μ ∧ IsFree a μ ∧ IsTreeable a μ ∧ cost a μ < 3 ∧
      ∃ π : X → Γ → unitInterval, MeasurePreserving π μ (shiftMeasure Γ) ∧
        ∀ g x, π (a g x) = shift Γ g (π x)) ∧
    IsAction (shift Γ) (shiftMeasure Γ) ∧ IsFree (shift Γ) (shiftMeasure Γ) ∧
      ¬ IsTreeable (shift Γ) (shiftMeasure Γ) ∧ 3 ≤ cost (shift Γ) (shiftMeasure Γ) := by
  obtain ⟨N, hN, hb⟩ := exists_blocks
  have hM : 101 * N < 101 * N + 1 := Nat.lt_succ_self _
  exact ⟨Gam N (101 * N + 1), inferInstance, inferInstance, isFinitelyPresented_gam,
    ⟨Wsp N (101 * N + 1), inferInstance, inferInstance, goodMeasure N (101 * N + 1), inferInstance,
      goodAction N (101 * N + 1), goodAction_spec hM⟩,
    isAction_shift _, isFree_shift _, not_isTreeable_shift hN hb hM, three_le_cost_shift hN hb⟩

end FreeActionsGeometricDimension
