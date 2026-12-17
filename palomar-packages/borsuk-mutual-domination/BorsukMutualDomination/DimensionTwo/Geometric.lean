/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Domination.Geometric

/-!
# The dimension of a finite complex and of its polyhedron

`exists_geometric_card_le`: a finite complex whose faces have at most `d` vertices is homeomorphic
to a finite polyhedron in some `ℝⁿ` whose simplices have at most `d` vertices.  It is the polyhedron
of `Geometric.lean`: its simplices are spanned by the images of the faces.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction

variable {V : Type} [Fintype V]

/-- A simplex of the polyhedron has at most as many vertices as the face that it comes from. -/
theorem card_le_of_mem_faces_geometric {L : FinComplex V} {d : ℕ} (hd : ∀ t ∈ L.faces, t.card ≤ d)
    {s : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))} (hs : s ∈ (geometric L).faces) :
    s.card ≤ d := by
  classical
  obtain ⟨t, ht, hst⟩ := exists_of_mem_faces_geometric hs
  have h : s = t.image vertex := Finset.coe_injective (hst.trans Finset.coe_image.symm)
  rw [h]
  exact Finset.card_image_le.trans (hd t ht)

/-- **A finite complex is homeomorphic to a finite polyhedron of the same dimension bound.** -/
theorem exists_geometric_card_le (L : FinComplex V) {d : ℕ} (hd : ∀ t ∈ L.faces, t.card ≤ d) :
    ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ d) ∧ Nonempty (L.space ≃ₜ K.space) :=
  ⟨_, geometric L, finite_faces_geometric L, fun _ hs ↦ card_le_of_mem_faces_geometric hd hs,
    ⟨homeomorphGeometric L⟩⟩

end BorsukMutualDomination
