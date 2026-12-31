/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import FreeActionsGeometricDimension.Dimension
public import FreeActionsGeometricDimension.TreeableShift

/-!
# Do all free actions of a group have the same geometric dimension? No

This file proves the statements of `Challenge.lean`. The question is on page 98 of D. Gaboriau,
*Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHÉS 95 (2002).
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory

/-- An action of a countable group has geometric dimension at most `1` exactly if it is
treeable. -/
theorem geometricDimensionLE_one_iff {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} {a : Γ → X → X}
    (ha : IsAction a μ) : GeometricDimensionLE a μ 1 ↔ IsTreeable a μ :=
  ⟨isTreeable_of_geometricDimensionLE_one (a := ha.bundle),
    geometricDimensionLE_one_of_isTreeable (a := ha.bundle)⟩

/-- A free action of dimension `0` exists only for finite groups. -/
theorem finite_of_geometricDimensionLE_zero {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : Γ → X → X} (ha : IsAction a μ) (hfree : IsFree a μ)
    (h : GeometricDimensionLE a μ 0) : Finite Γ :=
  finite_of_dimension_zero (a := ha.bundle) hfree h

/-- **Gaboriau (2002, page 98).** No: free actions of one group can have different geometric
dimensions. There is a finitely presented group `Γ` with a free action on a standard probability
space of geometric dimension `1`, while its Bernoulli shift, also free, has dimension more than `1`.
-/
theorem geometric_dimension_depends_on_action :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : Γ → X → X),
      IsAction a μ ∧ IsFree a μ ∧ geometricDimension a μ = 1) ∧
    IsAction (shift Γ) (shiftMeasure Γ) ∧ IsFree (shift Γ) (shiftMeasure Γ) ∧
      1 < geometricDimension (shift Γ) (shiftMeasure Γ) := by
  obtain ⟨Γ, iΓ, iC, hfp, ⟨X, iX, iB, μ, iμ, a, hact, hfree, htree, -⟩, hsa, hsfree, hnot, -⟩ :=
    treeable_not_strongly_treeable
  have hinf : ¬Finite Γ := fun _ => hnot (isTreeable_of_finite hsa.bundle)
  refine ⟨Γ, iΓ, iC, hfp, ⟨X, iX, iB, μ, iμ, a, hact, hfree, le_antisymm ?_ ?_⟩, hsa, hsfree, ?_⟩
  · have h1 : geometricDimension a μ ≤ ((1 : ℕ) : ℕ∞) :=
      iInf₂_le 1 ((geometricDimensionLE_one_iff hact).2 htree)
    rwa [Nat.cast_one] at h1
  · have h1 := le_geometricDimension (a := hact.bundle) (n := 0) fun h2 =>
      hinf (finite_of_geometricDimensionLE_zero hact hfree h2)
    rwa [zero_add, Nat.cast_one] at h1
  · have h1 := le_geometricDimension (a := hsa.bundle) (n := 1) fun h2 =>
      hnot ((geometricDimensionLE_one_iff hsa).1 h2)
    refine lt_of_lt_of_le ?_ h1
    exact_mod_cast Nat.lt_succ_self 1

end FreeActionsGeometricDimension
