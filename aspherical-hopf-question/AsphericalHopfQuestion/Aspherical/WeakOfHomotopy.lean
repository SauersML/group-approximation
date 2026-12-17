/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CubeExtension
public import AsphericalHopfQuestion.Aspherical.WeakContractible

/-!
# Vanishing homotopy groups give weakly contractible sets

A simply connected space whose homotopy groups in degree at least two vanish is weakly contractible:
maps from the boundary of a cube extend to the cube.  So the theorems on `WeaklyContractible` apply
to a space that is known to be simply connected with vanishing homotopy groups.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A simply connected space with vanishing higher homotopy groups is weakly contractible. -/
theorem WeaklyContractible.of_higherHomotopyTrivial [SimplyConnectedSpace X]
    (h : HigherHomotopyTrivial X) : WeaklyContractible (univ : Set X) := by
  haveI : Nonempty X := PathConnectedSpace.nonempty
  refine ⟨univ_nonempty, fun ι _ f hf _ ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := h.exists_extension_sphere hf
  exact ⟨g, hg, mapsTo_univ _ _, hgf⟩

/-- The same for a subset of a space. -/
theorem WeaklyContractible.of_higherHomotopyTrivial_coe {s : Set X} [SimplyConnectedSpace s]
    (h : HigherHomotopyTrivial s) : WeaklyContractible s := by
  have h1 := (WeaklyContractible.of_higherHomotopyTrivial h).image
    (IsInducing.subtypeVal : IsInducing (Subtype.val : s → X))
  rw [image_univ, Subtype.range_coe] at h1
  exact h1

end AsphericalHopfQuestion.Aspherical
