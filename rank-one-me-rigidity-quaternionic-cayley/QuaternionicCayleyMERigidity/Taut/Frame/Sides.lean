/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Statement
public import QuaternionicCayleyMERigidity.Taut.Frame.Defs

/-!
# The two sides of a coupling of a group with itself

`Γ × Γ` acts on `Ω`. `side true` is the first factor and `side false` the second one. A fundamental
domain for the kernel of `side true` is a fundamental domain for the second group, and the other way
round. With this both directions of a coupling are treated by one statement with a parameter
`i : Bool`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut

open Deform

variable {Γ : Type*} [Group Γ] {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]

/-- `X` is a fundamental domain of finite measure for the kernel of `side i`. -/
structure IsSideDomain (m : Measure Ω) (i : Bool) (X : Set Ω) : Prop where
  measurableSet : MeasurableSet X
  measure_ne_top : m X ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! γ : Γ × Γ, side i γ = 1 ∧ γ • ω ∈ X

variable {m : Measure Ω}

theorem IsRightDomain.isSideDomain {X : Set Ω} (h : IsRightDomain Γ Γ m X) :
    IsSideDomain (Γ := Γ) m true X := by
  refine ⟨h.measurableSet, h.measure_ne_top, ?_⟩
  filter_upwards [h.existsUnique] with ω hω
  obtain ⟨b, hb, hu⟩ := hω
  refine ⟨(1, b), ⟨rfl, hb⟩, ?_⟩
  rintro ⟨a, b'⟩ ⟨ha, hb'⟩
  obtain rfl : a = 1 := ha
  rw [hu b' hb']

theorem IsLeftDomain.isSideDomain {Y : Set Ω} (h : IsLeftDomain Γ Γ m Y) :
    IsSideDomain (Γ := Γ) m false Y := by
  refine ⟨h.measurableSet, h.measure_ne_top, ?_⟩
  filter_upwards [h.existsUnique] with ω hω
  obtain ⟨a, ha, hu⟩ := hω
  refine ⟨(a, 1), ⟨rfl, ha⟩, ?_⟩
  rintro ⟨a', b⟩ ⟨hb, ha'⟩
  obtain rfl : b = 1 := hb
  rw [hu a' ha']

/-- A coupling has a fundamental domain on each side. -/
theorem IsCoupling.exists_isSideDomain (h : IsCoupling Γ Γ m) (i : Bool) :
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X := by
  cases i with
  | true => exact h.right.imp fun _ hX => hX.isSideDomain
  | false => exact h.left.imp fun _ hY => hY.isSideDomain

end QuaternionicCayleyMERigidity.Lib.Taut
