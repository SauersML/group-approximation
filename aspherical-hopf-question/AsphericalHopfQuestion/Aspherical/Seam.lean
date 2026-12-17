/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Hang

/-!
# New edges between two sets of vertices

* `sew K S`: new edges `S` between the vertices of a graph `K`.
* `Seam`: group elements for new edges that run between two disjoint sets `R` and `R'` of vertices.
  Together with the group elements on `K` they are again multiplicative on triangles (`Seam.sew`).

In a cylinder `R` and `R'` are two circles of vertices (`CliqueCylinder.lean`).  The conditions
`apart` and `full` say that every clique that meets both sides lies in their union.  So the points
with half of their weight on each side form a wall.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set

noncomputable section

/-! ## New edges between two sets of vertices -/

/-- The graph with new edges. -/
def sew {U : Type} (K : SimpleGraph U) (S : U → U → Prop) : SimpleGraph U :=
  K ⊔ SimpleGraph.fromRel S

/-- Group elements `e u u'` for new edges `S u u'` from `R` to `R'`. -/
structure Seam {U : Type} {K : SimpleGraph U} {Γ : Type} [Group Γ] (κ : Voltage K Γ)
    (S : U → U → Prop) (R R' : Set U) where
  e : U → U → Γ
  left : ∀ u u', S u u' → u ∈ R
  right : ∀ u u', S u u' → u' ∈ R'
  disjoint : ∀ u, u ∈ R → u ∉ R'
  /-- In `K` nothing joins the two sides. -/
  apart : ∀ u u', u ∈ R → u' ∈ R' → ¬ K.Adj u u'
  /-- On a triangle with two new edges and one edge of `K` the group elements multiply. -/
  leftSide : ∀ u v u', S u u' → K.Adj u v → S v u' → κ.g u v * e v u' = e u u'
  rightSide : ∀ u u' v, S u u' → K.Adj u' v → S u v → e u u' * κ.g u' v = e u v
  /-- No vertex is joined in `K` to both ends of a new edge. -/
  full : ∀ u u' v, S u u' → K.Adj u v → ¬ K.Adj v u'

namespace Seam

variable {U : Type} {K : SimpleGraph U} {Γ : Type} [Group Γ] {κ : Voltage K Γ}
  {S : U → U → Prop} {R R' : Set U}

theorem adj_iff {u v : U} (s : Seam κ S R R') :
    (Aspherical.sew K S).Adj u v ↔ K.Adj u v ∨ S u v ∨ S v u := by
  rw [Aspherical.sew, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  refine or_congr Iff.rfl ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have h' : S u u := h.elim id id
  exact s.disjoint u (s.left u u h') (s.right u u h')

open Classical in
/-- The element of an edge: the new one along the seam, its inverse backwards, the old one
otherwise. -/
def val (s : Seam κ S R R') (u v : U) : Γ :=
  if S u v then s.e u v else if S v u then (s.e v u)⁻¹ else κ.g u v

variable (s : Seam κ S R R')

theorem val_new {u v : U} (h : S u v) : s.val u v = s.e u v := if_pos h

include s in
theorem not_back {u v : U} (h : S u v) : ¬ S v u := fun h' ↦
  s.disjoint u (s.left u v h) (s.right v u h')

theorem val_back {u v : U} (h : S v u) : s.val u v = (s.e v u)⁻¹ := by
  unfold val
  rw [if_neg (s.not_back h), if_pos h]

include s in
theorem not_new_of_adj {u v : U} (h : K.Adj u v) : ¬ S u v := fun h' ↦
  s.apart u v (s.left u v h') (s.right u v h') h

theorem val_old {u v : U} (h : K.Adj u v) : s.val u v = κ.g u v := by
  unfold val
  rw [if_neg (s.not_new_of_adj h), if_neg (s.not_new_of_adj h.symm)]

/-- Away from the new edges the elements are the old ones. -/
theorem val_other {u v : U} (h : ¬ S u v) (h' : ¬ S v u) : s.val u v = κ.g u v := by
  unfold val
  rw [if_neg h, if_neg h']

theorem val_symm {u v : U} (h : (Aspherical.sew K S).Adj u v) : s.val v u = (s.val u v)⁻¹ := by
  rcases s.adj_iff.1 h with h | h | h
  · rw [s.val_old h, s.val_old h.symm, κ.symm u v h]
  · rw [s.val_new h, s.val_back h]
  · rw [s.val_new h, s.val_back h, inv_inv]

/-- The triangles with a new edge `S u u'`, read from `u` over `v` to `u'`. -/
theorem val_over {u v u' : U} (h : S u u') (h₁ : (Aspherical.sew K S).Adj u v)
    (h₂ : (Aspherical.sew K S).Adj v u') : s.val u v * s.val v u' = s.val u u' := by
  rw [s.val_new h]
  rcases s.adj_iff.1 h₁ with h₁ | h₁ | h₁
  · rcases s.adj_iff.1 h₂ with h₂ | h₂ | h₂
    · exact absurd h₂ (s.full u u' v h h₁)
    · rw [s.val_old h₁, s.val_new h₂]
      exact s.leftSide u v u' h h₁ h₂
    · exact absurd (s.right u u' h) (s.disjoint u' (s.left u' v h₂))
  · rcases s.adj_iff.1 h₂ with h₂ | h₂ | h₂
    · rw [s.val_new h₁, s.val_old h₂]
      exact s.rightSide u v u' h₁ h₂ h
    · exact absurd (s.right u v h₁) (s.disjoint v (s.left v u' h₂))
    · exact absurd (s.right u u' h) (s.disjoint u' (s.left u' v h₂))
  · exact absurd (s.right v u h₁) (s.disjoint u (s.left u u' h))

include s in
/-- Between the two sides there are only the new edges. -/
theorem adj_sides {u u' : U} (hu : u ∈ R) (hu' : u' ∈ R') :
    (Aspherical.sew K S).Adj u u' ↔ S u u' := by
  rw [s.adj_iff]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl h)⟩
  rintro (h | h | h)
  · exact absurd h (s.apart u u' hu hu')
  · exact h
  · exact absurd hu' (s.disjoint u' (s.left u' u h))

include s in
/-- **The seam is a wall**: a vertex joined to both ends of a new edge lies on one of the sides. -/
theorem common {u u' v : U} (h : S u u') (h₁ : (Aspherical.sew K S).Adj u v)
    (h₂ : (Aspherical.sew K S).Adj v u') : v ∈ R ∨ v ∈ R' := by
  rcases s.adj_iff.1 h₁ with h₁ | h₁ | h₁
  · rcases s.adj_iff.1 h₂ with h₂ | h₂ | h₂
    · exact absurd h₂ (s.full u u' v h h₁)
    · exact Or.inl (s.left v u' h₂)
    · exact absurd (s.right u u' h) (s.disjoint u' (s.left u' v h₂))
  · exact Or.inr (s.right u v h₁)
  · exact absurd (s.right v u h₁) (s.disjoint u (s.left u u' h))

/-- **The group elements on the graph with the new edges.** -/
def sew : Voltage (Aspherical.sew K S) Γ where
  g := s.val
  self u := by
    have h : ¬ S u u := fun h ↦ s.disjoint u (s.left u u h) (s.right u u h)
    unfold val
    rw [if_neg h, if_neg h]
    exact κ.self u
  symm _ _ h := s.val_symm h
  tri u v w h₁ h₂ h₃ := by
    rcases s.adj_iff.1 h₃ with h | h | h
    · rcases s.adj_iff.1 h₁ with k | k | k
      · rcases s.adj_iff.1 h₂ with l | l | l
        · rw [s.val_old h, s.val_old k, s.val_old l]
          exact κ.tri u v w k l h
        · have e := s.val_over l h₁.symm h₃
          rw [← e, s.val_symm h₁, mul_inv_cancel_left]
        · have e := s.val_over l h₃.symm h₁
          rw [s.val_symm h₂.symm, ← e, s.val_symm h₁.symm, s.val_symm h₃]
          group
      · have e := s.val_over k h₃ h₂.symm
        rw [← e, s.val_symm h₂, inv_mul_cancel_right]
      · have e := s.val_over k h₂ h₃.symm
        rw [s.val_symm h₁.symm, ← e, s.val_symm h₃]
        group
    · exact s.val_over h h₁ h₂
    · have e := s.val_over h h₂.symm h₁.symm
      rw [s.val_symm h₃.symm, ← e, s.val_symm h₂, s.val_symm h₁]
      group

end Seam

end

end AsphericalHopfQuestion.Aspherical
