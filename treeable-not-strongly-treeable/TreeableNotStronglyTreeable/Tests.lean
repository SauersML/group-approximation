/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib
import TreeableNotStronglyTreeable.Answer

/-!
# Tests of the definitions

Each definition is tried on objects where the answer is known, at least one where it holds and one where it fails, so
that a definition that is accidentally always true or always false is caught. Nothing here is part of the compared
statement.
-/

set_option autoImplicit false

open MeasureTheory

namespace TreeableNotStronglyTreeable

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The trivial action: no point moves. -/
def still (Γ X : Type*) (_ : Γ) (x : X) : X := x

/-- The trivial action is an action. -/
example : IsAction (still Γ X) μ :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => MeasurePreserving.id μ⟩

/-- Sending all points to one point is not an action: `1` has to fix every point. -/
example (x y : X) (h : x ≠ y) : ¬ IsAction (fun (_ : Γ) (_ : X) => x) μ := fun H => h (H.one y)

/-- The Bernoulli shift is free. -/
example [Countable Γ] : IsFree (shift Γ) (shiftMeasure Γ) := isFree_shift Γ

/-- The trivial action of a group with more than one element is not free. -/
example [Nontrivial Γ] [IsProbabilityMeasure μ] : ¬ IsFree (still Γ X) μ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have h' : ∀ᵐ x ∂μ, ∀ g : Γ, still Γ X g x = x → g = 1 := h
  obtain ⟨x, hx⟩ := h'.exists
  exact hg (hx g rfl)

/-- The graph without edges is a graphing of the trivial action. -/
theorem isGraphing_bot : IsGraphing (still Γ X) μ (⊥ : SimpleGraph X) where
  measurableSet_adj := by simp
  reachable_iff := Filter.Eventually.of_forall fun x y => by
    constructor
    · rintro ⟨w⟩
      cases w with
      | nil => exact ⟨1, rfl⟩
      | cons h _ => exact absurd h (by simp)
    · rintro ⟨_, h⟩
      have h' : x = y := h
      rw [h']

/-- The complete graph on two points is not a graphing of the trivial action: its component is no orbit. -/
example : ¬ IsGraphing (still Γ Bool) (Measure.dirac true) (⊤ : SimpleGraph Bool) := by
  intro h
  obtain ⟨x, hx⟩ := h.reachable_iff.exists
  have hadj : (⊤ : SimpleGraph Bool).Adj x (!x) := by cases x <;> simp
  obtain ⟨g, hg⟩ := (hx (!x)).1 hadj.reachable
  have hg' : x = !x := hg
  cases x <;> simp at hg'

/-- The trivial action is treeable: every orbit is a tree with one point. -/
example : IsTreeable (still Γ X) μ := by
  refine ⟨⊥, isGraphing_bot, Filter.Eventually.of_forall fun x c hc => ?_⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons h _ => exact absurd h (by simp)

/-- There is a Bernoulli shift that is not treeable. -/
example : ∃ (Γ : Type) (_ : Group Γ), ¬ IsTreeable (shift Γ) (shiftMeasure Γ) := by
  obtain ⟨Γ, h1, -, -, -, -, -, h2, -⟩ := question_VI_2
  exact ⟨Γ, h1, h2⟩

/-- The trivial action has cost `0`. -/
example : cost (still Γ X) μ = 0 := by
  refine le_antisymm ((cost_le isGraphing_bot).trans ?_) zero_le
  simp [graphCost, SimpleGraph.neighborSet]

/-- There is a Bernoulli shift whose cost is not `0`. -/
example : ∃ (Γ : Type) (_ : Group Γ), cost (shift Γ) (shiftMeasure Γ) ≠ 0 := by
  obtain ⟨Γ, h1, -, -, -, -, -, -, h2⟩ := question_VI_2
  exact ⟨Γ, h1, fun h => by simp [h] at h2⟩

/-- The shift by `g` moves the coordinate at `1` to the place `g`. -/
example (g : Γ) (z : Γ → unitInterval) : shift Γ g z g = z 1 := congrArg z (inv_mul_cancel g)

/-- The measure of the Bernoulli shift is a probability measure. -/
example : IsProbabilityMeasure (shiftMeasure Γ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Γ => (volume : Measure unitInterval)))

end TreeableNotStronglyTreeable
