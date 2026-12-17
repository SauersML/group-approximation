/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BorsukMutualDomination.Defs
public import BorsukMutualDomination.DimensionTwo.Geometric

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one
where it holds and one where it fails. Nothing here is part of the compared statement.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

/-- Every space dominates itself. -/
example (X : Type) [TopologicalSpace X] : Dominates X X :=
  ⟨ContinuousMap.id X, ContinuousMap.id X, ContinuousMap.Homotopic.refl _⟩

/-- Every space with a point dominates a point. -/
example (X : Type) [TopologicalSpace X] (x : X) : Dominates X Unit :=
  ⟨ContinuousMap.const X (), ContinuousMap.const Unit x, ContinuousMap.Homotopic.refl _⟩

/-- The empty space does not dominate a point. -/
example : ¬ Dominates Empty Unit := by
  rintro ⟨-, s, -⟩
  exact (s ()).elim

/-- A point does not dominate two points: the identity of `Bool` is not homotopic to a constant map. -/
example : ¬ Dominates Unit Bool := by
  rintro ⟨r, s, ⟨H⟩⟩
  have key : ∀ b : Bool, r () = b := by
    intro b
    have hc : Continuous fun t : unitInterval ↦ H (t, b) := by fun_prop
    have h : H (0, b) = H (1, b) := hc.isConst_of_preconnectedSpace 0 1
    rw [H.apply_zero, H.apply_one] at h
    exact h
  exact Bool.false_ne_true ((key false).symm.trans (key true))

/-- The real line is not a compact ANR, because it is not compact. -/
example : ¬ IsCompactANR ℝ := fun h ↦ not_compactSpace_iff.2 inferInstance h.compact

/-- A point is a compact ANR. -/
example : IsCompactANR Unit where
  compact := inferInstance
  metrizable := inferInstance
  retract := fun Z _ _ _ _ ↦
    ⟨Set.univ, ContinuousMap.const _ (), isOpen_univ, Set.subset_univ _, fun _ _ ↦ rfl⟩

/-- The empty complex is a finite polyhedron, and its space is empty. -/
example : ∃ P : FinitePolyhedron, IsEmpty P.Space :=
  ⟨⟨0, ⊥, Set.finite_empty⟩, Set.isEmpty_coe_sort.mpr
    (Geometry.SimplicialComplex.space_bot (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)))⟩

/-- The dimension of the empty complex is at most zero. -/
example : FinitePolyhedron.DimensionAtMost ⟨0, ⊥, Set.finite_empty⟩ 0 :=
  fun _ hs ↦ (Set.notMem_empty _ hs).elim

open Construction in
/-- The dimension of a segment is at most one and not at most zero. -/
example : ∃ P : FinitePolyhedron, P.DimensionAtMost 1 ∧ ¬ P.DimensionAtMost 0 := by
  classical
  let L : FinComplex Bool :=
    { faces := Set.univ
      down_closed := by
        intros
        exact Set.mem_univ _
      singleton_mem := fun _ ↦ Set.mem_univ _ }
  refine ⟨⟨_, geometric L, finite_faces_geometric L⟩, fun s hs ↦ ?_, fun hd ↦ ?_⟩
  · exact card_le_of_mem_faces_geometric (L := L) (d := 2)
      (fun t _ ↦ (Finset.card_le_univ t).trans_eq Fintype.card_bool) hs
  · obtain ⟨s, hs, h⟩ := exists_mem_faces_geometric (L := L) (t := Finset.univ) (Set.mem_univ _)
      ⟨true, Finset.mem_univ _⟩
    have hv : ∀ b : Bool, vertex b ∈ s := fun b ↦ by
      have h1 : vertex b ∈ (s : Set (EuclideanSpace ℝ (Fin (Fintype.card Bool)))) := by
        rw [h]
        exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_univ b))
      exact Finset.mem_coe.1 h1
    have h2 : vertex true = vertex false := Finset.card_le_one.1 (hd s hs) _ (hv true) _ (hv false)
    exact absurd (linearIndependent_vertex.injective h2) (by decide)

end BorsukMutualDomination
