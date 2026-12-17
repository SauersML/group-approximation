/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Domination.Groups
public import BorsukMutualDomination.Domination.Loops
public import BorsukMutualDomination.Construction.Detect
public import BorsukMutualDomination.Construction.Tietze

/-!
# Two presentations whose complexes dominate each other

`exists_presentations`: there are two finite presentations whose complexes dominate each other and
whose groups are not isomorphic, and the second complex dominates itself by a map that kills a
loop.

The chain is this.  Let `A` present `U(G)`, let `L` be the presentation of `U(G) × G`, and
let `M` be the second step, which presents `U(G)` again (`exists_two_steps`).  With enough spheres,

* the complex of `M` dominates the complex of `L` (`dominates_killPres`);
* the complex of `L` dominates the complex of `A` (`productSplits`), by a map that kills the loop of
  a letter of `G`;
* the complex of `A` is equivalent to the complex of `M` (`tietzeEquivalence`), because the groups
  are the same and the numbers of spheres agree.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction
open scoped ContinuousMap

/-! ## Domination -/

namespace Dominates

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem trans (h : Dominates X Y) (h' : Dominates Y Z) : Dominates X Z := by
  obtain ⟨r, s, h1⟩ := h
  obtain ⟨r', s', h2⟩ := h'
  have h3 : (r'.comp ((r.comp s).comp s')).Homotopic
      (r'.comp ((ContinuousMap.id Y).comp s')) :=
    (ContinuousMap.Homotopic.refl r').comp (h1.comp (ContinuousMap.Homotopic.refl s'))
  exact ⟨r'.comp r, s.comp s', h3.trans h2⟩

theorem of_homotopyEquiv (e : X ≃ₕ Y) : Dominates X Y := ⟨e.toFun, e.invFun, e.right_inv⟩

/-- Domination does not change under homotopy equivalence. -/
theorem congr {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] (h : Dominates X Y)
    (e : X ≃ₕ X') (e' : Y ≃ₕ Y') : Dominates X' Y' :=
  ((of_homotopyEquiv e.symm).trans h).trans (of_homotopyEquiv e')

end Dominates

/-! ## More spheres do not change the group -/

theorem normalClosure_sph {S R : Type} (rel : R → List (S × Bool)) (κ : Type) :
    Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (PC.sph rel κ r)) =
      Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (rel r)) := by
  refine le_antisymm (Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr ?_))
    (Subgroup.normalClosure_mono (Set.range_subset_iff.mpr fun r ↦ ⟨Sum.inl r, rfl⟩))
  rintro (r | _)
  · exact Subgroup.subset_normalClosure ⟨r, rfl⟩
  · exact Subgroup.one_mem (Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (rel r)))

/-- An empty relator does not change the group. -/
noncomputable def spheresEquiv (P : PresData) (κ : Type) [Fintype κ] :
    (P.withSpheres κ).group ≃* P.group :=
  (QuotientGroup.quotientMulEquivOfEq (normalClosure_sph P.rel κ) :
    (FreeGroup P.S ⧸ Subgroup.normalClosure
      (Set.range fun r ↦ FreeGroup.mk (PC.sph P.rel κ r))) ≃*
    (FreeGroup P.S ⧸ Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (P.rel r))))

/-! ## The pair -/

/-- If the group of the product is not the group of `A`, then the complex of the product dominates
the complex of `A` with more spheres by a map that kills the loop of a letter `h_i`. -/
theorem dominatesKilling_product (D : ProductData) (κ : Type)
    (h : IsEmpty (D.A.group ≃* D.L.group)) : DominatesKilling (PC (PC.sph D.L.rel κ))
      (PC (PC.sph D.A.rel ((D.K ⊕ (D.A.S × D.T)) ⊕ κ))) := by
  obtain ⟨ρ, τ, hρ, hkill⟩ := productSplits D κ
  obtain ⟨i, hi⟩ := D.exists_letter_ne_one h
  have hloop : ¬ (PC.loop (PC.sph D.L.rel κ) (Sum.inr i)).Homotopic (Path.refl _) := by
    refine PC.loop_not_homotopic_refl D.L.letter ?_ hi
    have hlift : FreeGroup.lift D.L.letter = D.L.proj :=
      FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
    rintro (r | _)
    · rw [hlift]
      exact D.L.proj_rel r
    · change FreeGroup.lift D.L.letter 1 = 1
      exact map_one _
  exact ⟨ρ, τ, hρ, _, _, hloop, hkill i⟩

/-- **Two finite presentations whose complexes dominate each other and whose groups are not
isomorphic.**  The second complex dominates itself by a map that kills a loop. -/
theorem exists_presentations : ∃ P P' : PresData, Dominates (PC P.rel) (PC P'.rel) ∧
    Dominates (PC P'.rel) (PC P.rel) ∧ IsEmpty (P.group ≃* P'.group) ∧
      DominatesKilling (PC P'.rel) (PC P'.rel) := by
  obtain ⟨D, g, ⟨eK⟩, hne⟩ := exists_two_steps
  obtain ⟨M, hM⟩ : ∃ M, M = killPres (withA D D.L) g := ⟨_, rfl⟩
  have hcard : Fintype.card ((D.K ⊕ (D.A.S × D.T)) ⊕
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S))) = Fintype.card (M.R ⊕ D.A.S) := by
    subst hM
    change Fintype.card ((D.K ⊕ (D.A.S × D.T)) ⊕
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ ((D.A.S ⊕ D.T) ⊕ D.T)))) =
      Fintype.card (((((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ (D.T ⊕ D.K)) ⊕
        (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ D.A.S)
    simp only [Fintype.card_sum, Fintype.card_prod]
    ring
  -- `M` dominates `L`
  have h1 : Dominates (PC (PC.sph M.rel (D.A.R ⊕ M.S))) (PC (PC.sph D.L.rel
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S)))) := by
    subst hM
    exact dominates_killPres (withA D D.L) g _
  -- `L` dominates `A`, by a map that kills a loop
  have h2 := dominatesKilling_product D ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S)) hne
  -- `A` is equivalent to `M`
  have eM : M.group ≃* D.A.group := by
    subst hM
    exact eK
  obtain ⟨E⟩ := PresData.tietzeEquivalence M D.A ⟨eM⟩
  have h3 := Dominates.of_homotopyEquiv
    ((PC.relabelEquiv D.A.rel (Fintype.equivOfCardEq hcard)).trans E.symm)
  have h4 := h2.trans h3
  exact ⟨M.withSpheres (D.A.R ⊕ M.S), D.L.withSpheres
    ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S)), h1, h4.dominates, ⟨fun e ↦
      hne.false (eM.symm.trans ((spheresEquiv M _).symm.trans (e.trans (spheresEquiv D.L _))))⟩,
    h4.trans h1⟩

end BorsukMutualDomination
