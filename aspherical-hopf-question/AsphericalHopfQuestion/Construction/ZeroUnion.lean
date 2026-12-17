/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.SubspaceHomology

/-!
# When the homology of a union vanishes

If the homology of two open sets vanishes in degree `i + 1`, and that of their intersection in degree
`i`, the homology of the union vanishes in degree `i + 1`.
-/

@[expose] public section

set_option autoImplicit false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Construction

open CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {X : Type} [TopologicalSpace X]

theorem isZero_homology_congr {i : ℕ} {S T : Set X} (h : S = T) (hS : IsZero (Homology i S)) :
    IsZero (Homology i T) := by
  subst h
  exact hS

theorem isZero_homology_union {U V : Set X} (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (h₁ : IsZero (Homology (i + 1) U)) (h₂ : IsZero (Homology (i + 1) V))
    (h₀ : IsZero (Homology i ↥(U ∩ V))) : IsZero (Homology (i + 1) ↥(U ∪ V)) := by
  haveI := ModuleCat.subsingleton_of_isZero h₁
  haveI := ModuleCat.subsingleton_of_isZero h₂
  haveI := ModuleCat.subsingleton_of_isZero h₀
  have h : ∀ a : Homology (i + 1) ↥(U ∪ V), a = 0 := fun a => by
    obtain ⟨u, v, rfl⟩ := exists_of_mvδ_eq_zero i hU hV a (Subsingleton.elim _ _)
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]
  haveI : Subsingleton (Homology (i + 1) ↥(U ∪ V)) := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end AsphericalHopfQuestion.Construction
