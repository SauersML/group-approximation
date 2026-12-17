/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.ConvexUnion

/-!
# A finite complex as a polyhedron in Euclidean space

`FinComplex.space` realizes a finite simplicial complex in `V → ℝ`, normalized by largest value `1`.
`FinitePolyhedron` speaks of Mathlib's `Geometry.SimplicialComplex` in `ℝⁿ`.  This file goes from one
to the other.

* `geometric L`: the complex in `ℝⁿ`, with `n` the number of vertices, whose vertices are the
  standard basis vectors.
* `mem_space_geometric`: its points are the points with nonnegative coordinates and sum `1` whose
  coordinates vanish outside a face.
* `homeomorphGeometric`: `L.space` is homeomorphic to it.  One map divides by the sum of the
  coordinates, the other by the largest coordinate.
* `exists_geometric`: the statement in the form in which it is used.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction

variable {V : Type} [Fintype V]

/-! ## The vertices -/

/-- The standard basis vector of the vertex `v`. -/
noncomputable def vertex (v : V) : EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  EuclideanSpace.single (Fintype.equivFin V v) (1 : ℝ)

theorem vertex_self (v : V) : vertex v (Fintype.equivFin V v) = 1 := by
  unfold vertex
  rw [PiLp.single_apply, if_pos rfl]

theorem vertex_ne {u v : V} (h : u ≠ v) : vertex v (Fintype.equivFin V u) = 0 := by
  unfold vertex
  rw [PiLp.single_apply, if_neg fun h' ↦ h ((Fintype.equivFin V).injective h')]

/-- The coordinates of a combination of the vertices are its coefficients. -/
theorem sum_smul_vertex_apply (c : V → ℝ) (u : V) :
    (∑ v, c v • vertex v) (Fintype.equivFin V u) = c u := by
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single u]
  · rw [PiLp.smul_apply, vertex_self, smul_eq_mul, mul_one]
  · intro v _ hvu
    rw [PiLp.smul_apply, vertex_ne hvu.symm, smul_eq_mul, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ u) h

/-- Every point is the combination of the vertices with its own coordinates. -/
theorem sum_coord_smul_vertex (p : EuclideanSpace ℝ (Fin (Fintype.card V))) :
    ∑ v : V, p (Fintype.equivFin V v) • vertex v = p := by
  refine PiLp.ext fun i ↦ ?_
  obtain ⟨u, rfl⟩ := (Fintype.equivFin V).surjective i
  exact sum_smul_vertex_apply (fun v ↦ p (Fintype.equivFin V v)) u

theorem linearIndependent_vertex : LinearIndependent ℝ (vertex (V := V)) := by
  refine Fintype.linearIndependent_iff.2 fun c hc u ↦ ?_
  exact (sum_smul_vertex_apply c u).symm.trans
    (congrArg (fun p : EuclideanSpace ℝ (Fin (Fintype.card V)) ↦ p (Fintype.equivFin V u)) hc)

/-! ## The complex -/

/-- The nonempty faces of `L`, as one of Mathlib's abstract complexes. -/
def abstractComplex (L : FinComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ L.faces ∧ s.Nonempty}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.2, fun t hts ht ↦ ⟨L.down_closed hs.1 hts, ht⟩⟩

open Classical in
/-- The complex `L` on the standard basis vectors of `ℝⁿ`. -/
noncomputable def geometric (L : FinComplex V) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V))) :=
  Geometry.SimplicialComplex.ofAffineIndependent ((abstractComplex L).map vertex) (by
    refine linearIndependent_vertex.affineIndependent.range.mono fun x hx ↦ ?_
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, _, rfl⟩ := hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hxs)
    exact Set.mem_range_self v)

theorem finite_faces_geometric (L : FinComplex V) : (geometric L).faces.Finite :=
  (Set.toFinite (abstractComplex L).faces).image _

theorem exists_of_mem_faces_geometric {L : FinComplex V}
    {s : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))} (hs : s ∈ (geometric L).faces) :
    ∃ t ∈ L.faces, (s : Set (EuclideanSpace ℝ (Fin (Fintype.card V)))) = vertex '' (t : Set V) := by
  classical
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨t, ht.1, Finset.coe_image⟩

theorem exists_mem_faces_geometric {L : FinComplex V} {t : Finset V} (ht : t ∈ L.faces)
    (hne : t.Nonempty) : ∃ s ∈ (geometric L).faces,
      (s : Set (EuclideanSpace ℝ (Fin (Fintype.card V)))) = vertex '' (t : Set V) := by
  classical
  exact ⟨_, ⟨t, ⟨ht, hne⟩, rfl⟩, Finset.coe_image⟩

/-! ## Its points -/

/-- The points of the simplex spanned by the vertices in `t`. -/
def simplexPoints (t : Finset V) : Set (EuclideanSpace ℝ (Fin (Fintype.card V))) :=
  {p | (∀ v, 0 ≤ p (Fintype.equivFin V v)) ∧ ∑ v, p (Fintype.equivFin V v) = 1 ∧
    ∀ v, v ∉ t → p (Fintype.equivFin V v) = 0}

theorem convex_simplexPoints (t : Finset V) : Convex ℝ (simplexPoints t) := by
  intro p hp q hq a c ha hc hac
  have hval : ∀ v, (a • p + c • q) (Fintype.equivFin V v) =
      a * p (Fintype.equivFin V v) + c * q (Fintype.equivFin V v) := fun _ ↦ rfl
  refine ⟨fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
  · rw [hval]
    exact add_nonneg (mul_nonneg ha (hp.1 v)) (mul_nonneg hc (hq.1 v))
  · rw [Finset.sum_congr rfl fun v _ ↦ hval v, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp.2.1, hq.2.1, mul_one, mul_one, hac]
  · rw [hval, hp.2.2 v hv, hq.2.2 v hv, mul_zero, mul_zero, add_zero]

theorem vertex_mem_simplexPoints {t : Finset V} {v : V} (hv : v ∈ t) :
    vertex v ∈ simplexPoints t := by
  refine ⟨fun u ↦ ?_, ?_, fun u hu ↦ vertex_ne fun h ↦ hu (h ▸ hv)⟩
  · by_cases h : u = v
    · rw [h, vertex_self]
      exact zero_le_one
    · exact (vertex_ne h).ge
  · have h0 : ∀ u ∈ (Finset.univ : Finset V), u ≠ v → vertex v (Fintype.equivFin V u) = 0 :=
      fun _ _ hu ↦ vertex_ne hu
    rw [Finset.sum_eq_single v h0 fun h ↦ absurd (Finset.mem_univ v) h, vertex_self]

theorem convexHull_vertex_image {t : Finset V} (ht : t.Nonempty) :
    convexHull ℝ (vertex '' (t : Set V)) = simplexPoints t := by
  classical
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_simplexPoints t)) fun p hp ↦ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact vertex_mem_simplexPoints (Finset.mem_coe.1 hv)
  · obtain ⟨u, hu⟩ := ht
    have hsum : p = ∑ v : V, p (Fintype.equivFin V v) • vertex (if v ∈ t then v else u) := by
      refine (sum_coord_smul_vertex p).symm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
      split_ifs with hv
      · rfl
      · rw [hp.2.2 v hv, zero_smul, zero_smul]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ ↦ hp.1 v) hp.2.1 fun v _ ↦
      subset_convexHull ℝ _ (Set.mem_image_of_mem _ ?_)
    split_ifs with hv
    · exact Finset.mem_coe.2 hv
    · exact Finset.mem_coe.2 hu

/-- The points of `geometric L`. -/
theorem mem_space_geometric {L : FinComplex V} {p : EuclideanSpace ℝ (Fin (Fintype.card V))} :
    p ∈ (geometric L).space ↔ ∃ t ∈ L.faces, p ∈ simplexPoints t := by
  constructor
  · intro hp
    obtain ⟨s, hs, hps⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
    have hne := Geometry.SimplicialComplex.nonempty_of_mem_faces hs
    obtain ⟨t, ht, hst⟩ := exists_of_mem_faces_geometric hs
    have htne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      have hx' : x ∈ vertex '' (t : Set V) := by
        rw [← hst]
        exact Finset.mem_coe.2 hx
      obtain ⟨v, hv, _⟩ := hx'
      exact ⟨v, Finset.mem_coe.1 hv⟩
    rw [hst, convexHull_vertex_image htne] at hps
    exact ⟨t, ht, hps⟩
  · rintro ⟨t, ht, hp⟩
    have htne : t.Nonempty := by
      by_contra hcon
      have h0 : ∑ v, p (Fintype.equivFin V v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ hp.2.2 v fun hv ↦ hcon ⟨v, hv⟩
      exact one_ne_zero (hp.2.1.symm.trans h0)
    obtain ⟨s, hs, hst⟩ := exists_mem_faces_geometric ht htne
    refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, ?_⟩
    rw [hst, convexHull_vertex_image htne]
    exact hp

/-! ## The homeomorphism -/

theorem sum_pos_of_mem_space {L : FinComplex V} {x : V → ℝ} (hx : x ∈ L.space) :
    0 < ∑ v, x v := by
  obtain ⟨v, hv⟩ := hx.2.1
  exact Finset.sum_pos' (fun w _ ↦ (hx.1 w).1) ⟨v, Finset.mem_univ v, by rw [hv]; exact one_pos⟩

/-- Divide by the sum of the coordinates. -/
noncomputable def toGeometric (x : V → ℝ) : EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  ∑ v, ((∑ w, x w)⁻¹ * x v) • vertex v

theorem toGeometric_apply (x : V → ℝ) (v : V) :
    toGeometric x (Fintype.equivFin V v) = (∑ w, x w)⁻¹ * x v :=
  sum_smul_vertex_apply (fun v ↦ (∑ w, x w)⁻¹ * x v) v

theorem toGeometric_mem {L : FinComplex V} {x : V → ℝ} (hx : x ∈ L.space) :
    toGeometric x ∈ (geometric L).space := by
  have hpos := sum_pos_of_mem_space hx
  obtain ⟨t, ht, hxt⟩ := hx.2.2
  refine mem_space_geometric.2 ⟨t, ht, fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
  · rw [toGeometric_apply]
    exact mul_nonneg (inv_nonneg.2 hpos.le) (hx.1 v).1
  · rw [Finset.sum_congr rfl fun v _ ↦ toGeometric_apply x v, ← Finset.mul_sum,
      inv_mul_cancel₀ hpos.ne']
  · have h0 : x v = 0 := le_antisymm (not_lt.1 fun h ↦ hv (hxt v h)) (hx.1 v).1
    rw [toGeometric_apply, h0, mul_zero]

/-- The coordinates of a point, as a function on the vertices. -/
noncomputable def coords (p : EuclideanSpace ℝ (Fin (Fintype.card V))) : V → ℝ :=
  fun v ↦ p (Fintype.equivFin V v)

theorem coords_ne_zero {L : FinComplex V} {p : EuclideanSpace ℝ (Fin (Fintype.card V))}
    (hp : p ∈ (geometric L).space) : coords p ≠ 0 := by
  obtain ⟨_, _, _, h1, _⟩ := mem_space_geometric.1 hp
  intro h
  have h0 : ∑ v : V, p (Fintype.equivFin V v) = 0 := Finset.sum_eq_zero fun v _ ↦ congrFun h v
  exact one_ne_zero (h1.symm.trans h0)

theorem normalize_coords_mem {L : FinComplex V} {p : EuclideanSpace ℝ (Fin (Fintype.card V))}
    (hp : p ∈ (geometric L).space) : ‖coords p‖⁻¹ • coords p ∈ L.space := by
  obtain ⟨t, ht, h0, _, h⟩ := mem_space_geometric.1 hp
  refine normalize_mem_space ht h0 (coords_ne_zero hp) fun v hv ↦ ?_
  by_contra hvt
  exact hv.ne' (h v hvt)

theorem normalize_coords_toGeometric {L : FinComplex V} {x : V → ℝ} (hx : x ∈ L.space) :
    ‖coords (toGeometric x)‖⁻¹ • coords (toGeometric x) = x := by
  have hpos : 0 < (∑ w, x w)⁻¹ := inv_pos.2 (sum_pos_of_mem_space hx)
  have hc : coords (toGeometric x) = (∑ w, x w)⁻¹ • x := funext fun v ↦ toGeometric_apply x v
  rw [hc, norm_smul_of_nonneg hpos.le, norm_eq_one_of_mem_space hx, mul_one,
    inv_smul_smul₀ hpos.ne']

theorem toGeometric_normalize_coords {L : FinComplex V}
    {p : EuclideanSpace ℝ (Fin (Fintype.card V))} (hp : p ∈ (geometric L).space) :
    toGeometric (‖coords p‖⁻¹ • coords p) = p := by
  obtain ⟨_, _, _, h1, _⟩ := mem_space_geometric.1 hp
  have hc : ‖coords p‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (coords_ne_zero hp))
  have hsum : ∑ w, (‖coords p‖⁻¹ • coords p) w = ‖coords p‖⁻¹ := by
    have h : ∑ w, ‖coords p‖⁻¹ * coords p w = ‖coords p‖⁻¹ := by
      rw [← Finset.mul_sum]
      exact (congrArg (fun r ↦ ‖coords p‖⁻¹ * r) h1).trans (mul_one _)
    exact h
  refine Eq.trans ?_ (sum_coord_smul_vertex p)
  unfold toGeometric
  rw [hsum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact congrArg (fun r : ℝ ↦ r • vertex v) (inv_mul_cancel_left₀ hc (coords p v))

theorem continuous_coords : Continuous (coords (V := V)) := by
  unfold coords
  fun_prop

variable (L : FinComplex V)

theorem continuous_toGeometric : Continuous fun x : L.space ↦ toGeometric (x : V → ℝ) := by
  have hval : ∀ v : V, Continuous fun x : L.space ↦ (x : V → ℝ) v := fun v ↦
    (continuous_apply v).comp continuous_subtype_val
  have hsum : Continuous fun x : L.space ↦ ∑ w, (x : V → ℝ) w :=
    continuous_finsetSum _ fun w _ ↦ hval w
  have hne : ∀ x : L.space, ∑ w, (x : V → ℝ) w ≠ 0 := fun x ↦ (sum_pos_of_mem_space x.2).ne'
  unfold toGeometric
  exact continuous_finsetSum _ fun v _ ↦ ((hsum.inv₀ hne).mul (hval v)).smul continuous_const

theorem continuous_normalize_coords : Continuous fun p : (geometric L).space ↦
    ‖coords (p : EuclideanSpace ℝ (Fin (Fintype.card V)))‖⁻¹ •
      coords (p : EuclideanSpace ℝ (Fin (Fintype.card V))) := by
  have hc : Continuous fun p : (geometric L).space ↦
      coords (p : EuclideanSpace ℝ (Fin (Fintype.card V))) :=
    continuous_coords.comp continuous_subtype_val
  have hne : ∀ p : (geometric L).space,
      ‖coords (p : EuclideanSpace ℝ (Fin (Fintype.card V)))‖ ≠ 0 := fun p ↦
    norm_ne_zero_iff.2 (coords_ne_zero p.2)
  exact (hc.norm.inv₀ hne).smul hc

/-- **The two realizations of a finite complex are homeomorphic.** -/
noncomputable def homeomorphGeometric : L.space ≃ₜ (geometric L).space where
  toFun x := ⟨toGeometric (x : V → ℝ), toGeometric_mem x.2⟩
  invFun p := ⟨‖coords (p : EuclideanSpace ℝ (Fin (Fintype.card V)))‖⁻¹ •
    coords (p : EuclideanSpace ℝ (Fin (Fintype.card V))), normalize_coords_mem p.2⟩
  left_inv x := by
    refine Subtype.ext ?_
    dsimp only
    exact normalize_coords_toGeometric x.2
  right_inv p := by
    refine Subtype.ext ?_
    dsimp only
    exact toGeometric_normalize_coords p.2
  continuous_toFun := (continuous_toGeometric L).subtype_mk _
  continuous_invFun := (continuous_normalize_coords L).subtype_mk _

/-- A finite complex is homeomorphic to a finite polyhedron in some `ℝⁿ`. -/
theorem exists_geometric : ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
    K.faces.Finite ∧ Nonempty (L.space ≃ₜ K.space) :=
  ⟨_, geometric L, finite_faces_geometric L, ⟨homeomorphGeometric L⟩⟩

end BorsukMutualDomination
