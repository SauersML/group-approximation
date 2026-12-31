/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import FreeActionsGeometricDimension.Defs

/-!
# Actions as one object

The proofs about complexes use an action bundled with its laws.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory

/-- A measure preserving action of the group `Γ` on the space `X` with the measure `μ`. -/
structure PMPAction (Γ : Type*) [Group Γ] {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- The action. -/
  act : Γ → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  measurePreserving : ∀ g, MeasurePreserving (act g) μ μ

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The bundled form of an action. -/
def IsAction.bundle {a : Γ → X → X} (h : IsAction a μ) : PMPAction Γ μ :=
  ⟨a, h.one, h.mul, h.measurePreserving⟩

/-- The orbit of the point `x`. -/
def orbit (a : PMPAction Γ μ) (x : X) : Set X := Set.range fun g => a.act g x

end FreeActionsGeometricDimension
