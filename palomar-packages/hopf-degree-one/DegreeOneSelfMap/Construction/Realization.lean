/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.ConvexUnion

/-!
# A finite simplicial complex in Euclidean space

The proof uses a realization of a finite complex by functions on the vertices with largest value
`1` (`FinComplex.space`).  The usual realization consists of the functions with sum `1`.  Dividing
by the sum, or by the largest value, takes one to the other.  So `FinComplex.space` is homeomorphic
to the space of a finite simplicial complex in some `ℝᵈ`, in the sense of Mathlib's
`Geometry.SimplicialComplex` (`FinComplex.exists_homeomorph_geometric`).
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

noncomputable section

namespace FinComplex

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The vertices -/

open Classical in
/-- The vertex of `v` in `E`: the image of a unit vector under an isomorphism of `V → ℝ` with
`E`. -/
def vertex (T : (V → ℝ) ≃L[ℝ] E) (v : V) : E := T (Pi.single v (1 : ℝ))

omit [Fintype V] in
open Classical in
theorem symm_vertex_self (T : (V → ℝ) ≃L[ℝ] E) (v : V) : T.symm (vertex T v) v = 1 := by
  rw [vertex, T.symm_apply_apply, Pi.single_eq_same]

omit [Fintype V] in
open Classical in
theorem symm_vertex_of_ne (T : (V → ℝ) ≃L[ℝ] E) {v w : V} (h : w ≠ v) :
    T.symm (vertex T v) w = 0 := by
  rw [vertex, T.symm_apply_apply, Pi.single_eq_of_ne h]

/-- The coordinates of a point are its weights at the vertices. -/
theorem sum_smul_vertex (T : (V → ℝ) ≃L[ℝ] E) (x : E) : ∑ v, T.symm x v • vertex T v = x := by
  apply T.symm.injective
  funext w
  rw [map_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single w (fun v _ hv ↦ ?_) fun h ↦ absurd (Finset.mem_univ w) h).trans ?_
  · rw [map_smul, Pi.smul_apply, symm_vertex_of_ne T hv.symm, smul_zero]
  · rw [map_smul, Pi.smul_apply, symm_vertex_self, smul_eq_mul, mul_one]

theorem linearIndependent_vertex (T : (V → ℝ) ≃L[ℝ] E) : LinearIndependent ℝ (vertex T) := by
  refine Fintype.linearIndependent_iff.2 fun g hg v ↦ ?_
  have h : T.symm (∑ w, g w • vertex T w) v = g v := by
    rw [map_sum, Finset.sum_apply]
    refine (Finset.sum_eq_single v (fun w _ hw ↦ ?_) fun h ↦ absurd (Finset.mem_univ v) h).trans ?_
    · rw [map_smul, Pi.smul_apply, symm_vertex_of_ne T hw.symm, smul_zero]
    · rw [map_smul, Pi.smul_apply, symm_vertex_self, smul_eq_mul, mul_one]
  rw [← h, hg]
  exact congrFun (map_zero T.symm) v

open Classical in
/-- The simplex on the vertices of `s`: nonnegative coordinates with sum `1` that vanish outside
`s`. -/
theorem mem_convexHull_vertex_iff (T : (V → ℝ) ≃L[ℝ] E) (s : Finset V) (x : E) :
    x ∈ convexHull ℝ ((s.image (vertex T) : Finset E) : Set E) ↔
      (∀ v, 0 ≤ T.symm x v) ∧ ∑ v, T.symm x v = 1 ∧ ∀ v, v ∉ s → T.symm x v = 0 := by
  constructor
  · intro hx
    have hC : Convex ℝ {y : E | (∀ v, 0 ≤ T.symm y v) ∧ ∑ v, T.symm y v = 1 ∧
        ∀ v, v ∉ s → T.symm y v = 0} := by
      intro y hy z hz a b ha hb hab
      have h : ∀ v, T.symm (a • y + b • z) v = a * T.symm y v + b * T.symm z v := by
        intro v
        rw [map_add, map_smul, map_smul]
        rfl
      refine ⟨fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
      · rw [h]
        exact add_nonneg (mul_nonneg ha (hy.1 v)) (mul_nonneg hb (hz.1 v))
      · refine (Finset.sum_congr rfl fun v _ ↦ h v).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy.2.1, hz.2.1, mul_one,
          mul_one, hab]
      · rw [h, hy.2.2 v hv, hz.2.2 v hv, mul_zero, mul_zero, add_zero]
    refine convexHull_min ?_ hC hx
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine ⟨fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
    · by_cases hvw : v = w
      · rw [hvw, symm_vertex_self]
        exact zero_le_one
      · exact (symm_vertex_of_ne T hvw).ge
    · exact (Finset.sum_eq_single w (fun v _ hv ↦ symm_vertex_of_ne T hv)
        fun h ↦ absurd (Finset.mem_univ w) h).trans (symm_vertex_self T w)
    · exact symm_vertex_of_ne T fun e ↦ hv (e.symm ▸ hw)
  · rintro ⟨h0, h1, h2⟩
    have hsum : ∑ v ∈ s, T.symm x v = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ h2 v hv).trans h1
    have hx : ∑ v ∈ s, T.symm x v • vertex T v = x := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ ?_).trans (sum_smul_vertex T x)
      rw [h2 v hv, zero_smul]
    have h := (convex_convexHull ℝ ((s.image (vertex T) : Finset E) : Set E)).sum_mem
      (t := s) (w := T.symm x) (z := vertex T) (fun v _ ↦ h0 v) hsum fun v hv ↦
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (vertex T) hv))
    rwa [hx] at h

/-! ## The complex -/

/-- The nonempty faces, as an abstract simplicial complex of Mathlib. -/
def nonemptyFaces (L : FinComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ L.faces ∧ s.Nonempty}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.2, fun t hts ht ↦ ⟨L.down_closed hs.1 hts, ht⟩⟩

open Classical in
/-- The complex in `E` whose simplices are spanned by the vertices of the faces. -/
def realize (L : FinComplex V) (T : (V → ℝ) ≃L[ℝ] E) : Geometry.SimplicialComplex ℝ E :=
  Geometry.SimplicialComplex.ofAffineIndependent (L.nonemptyFaces.map (vertex T))
    (by
      refine (linearIndependent_vertex T).affineIndependent.range.mono fun x hx ↦ ?_
      obtain ⟨t, ⟨s, -, rfl⟩, hxt⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hxt)
      exact ⟨v, rfl⟩)

theorem finite_faces_realize (L : FinComplex V) (T : (V → ℝ) ≃L[ℝ] E) :
    (L.realize T).faces.Finite := by
  classical
  have h : ((fun s : Finset V ↦ s.image (vertex T)) '' L.nonemptyFaces.faces).Finite :=
    (Set.toFinite _).image _
  exact h

open Classical in
/-- The points of the complex in `E`, by their coordinates. -/
theorem mem_space_realize_iff (L : FinComplex V) (T : (V → ℝ) ≃L[ℝ] E) (x : E) :
    x ∈ (L.realize T).space ↔ ∃ s ∈ L.faces,
      (∀ v, 0 ≤ T.symm x v) ∧ ∑ v, T.symm x v = 1 ∧ ∀ v, v ∉ s → T.symm x v = 0 := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    exact ⟨s, hs.1, (mem_convexHull_vertex_iff T s x).1 hx⟩
  · rintro ⟨s, hs, hx⟩
    have hne : s.Nonempty := by
      by_contra h
      have h0 : ∑ v, T.symm x v = 0 := Finset.sum_eq_zero fun v _ ↦
        hx.2.2 v fun hv ↦ h ⟨v, hv⟩
      exact zero_ne_one (h0.symm.trans hx.2.1)
    exact ⟨s.image (vertex T), ⟨s, ⟨hs, hne⟩, rfl⟩, (mem_convexHull_vertex_iff T s x).2 hx⟩

/-! ## The homeomorphism -/

theorem sum_pos_of_mem_space {L : FinComplex V} {y : V → ℝ} (hy : y ∈ L.space) :
    0 < ∑ v, y v := by
  obtain ⟨h0, ⟨v, hv⟩, -⟩ := hy
  exact Finset.sum_pos' (fun w _ ↦ (h0 w).1) ⟨v, Finset.mem_univ v, by rw [hv]; exact one_pos⟩

/-- A point with largest value `1`, divided by its sum. -/
theorem mem_space_realize (L : FinComplex V) (T : (V → ℝ) ≃L[ℝ] E) {y : V → ℝ}
    (hy : y ∈ L.space) : T ((∑ v, y v)⁻¹ • y) ∈ (L.realize T).space := by
  have hS := sum_pos_of_mem_space hy
  obtain ⟨h0, -, s, hs, hsupp⟩ := hy
  refine (L.mem_space_realize_iff T _).2 ⟨s, hs, ?_⟩
  rw [T.symm_apply_apply]
  refine ⟨fun v ↦ mul_nonneg (inv_nonneg.2 hS.le) (h0 v).1, ?_, fun v hv ↦ ?_⟩
  · change ∑ v, (∑ w, y w)⁻¹ * y v = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  · have h : y v = 0 := le_antisymm (not_lt.1 fun hlt ↦ hv (hsupp v hlt)) (h0 v).1
    change (∑ w, y w)⁻¹ * y v = 0
    rw [h, mul_zero]

theorem symm_ne_zero {L : FinComplex V} {T : (V → ℝ) ≃L[ℝ] E} {x : E}
    (hx : x ∈ (L.realize T).space) : T.symm x ≠ 0 := by
  obtain ⟨s, -, -, h1, -⟩ := (L.mem_space_realize_iff T x).1 hx
  intro h
  rw [h] at h1
  simp at h1

/-- A point with sum `1`, divided by its largest value. -/
theorem normalize_symm_mem_space (L : FinComplex V) (T : (V → ℝ) ≃L[ℝ] E) {x : E}
    (hx : x ∈ (L.realize T).space) : ‖T.symm x‖⁻¹ • T.symm x ∈ L.space := by
  obtain ⟨s, hs, h0, -, h2⟩ := (L.mem_space_realize_iff T x).1 hx
  refine normalize_mem_space hs h0 (symm_ne_zero hx) fun v hv ↦ ?_
  by_contra h
  exact hv.ne' (h2 v h)

/-- **The two realizations are homeomorphic.**  One divides by the sum, or by the largest value. -/
def homeomorph (L : FinComplex V) (T : (V → ℝ) ≃L[ℝ] E) : L.space ≃ₜ (L.realize T).space where
  toFun y := ⟨T ((∑ v, y.1 v)⁻¹ • y.1), L.mem_space_realize T y.2⟩
  invFun x := ⟨‖T.symm x.1‖⁻¹ • T.symm x.1, L.normalize_symm_mem_space T x.2⟩
  left_inv y := by
    have hS := sum_pos_of_mem_space y.2
    refine Subtype.ext ?_
    change ‖T.symm (T ((∑ v, y.1 v)⁻¹ • y.1))‖⁻¹ • T.symm (T ((∑ v, y.1 v)⁻¹ • y.1)) = y.1
    rw [T.symm_apply_apply, norm_smul, norm_eq_one_of_mem_space y.2, mul_one, norm_inv,
      Real.norm_of_nonneg hS.le, inv_inv, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  right_inv x := by
    obtain ⟨s, -, -, h1, -⟩ := (L.mem_space_realize_iff T x.1).1 x.2
    have hn : ‖T.symm x.1‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (symm_ne_zero x.2))
    have h : ∑ v, (‖T.symm x.1‖⁻¹ • T.symm x.1) v = ‖T.symm x.1‖⁻¹ := by
      change ∑ v, ‖T.symm x.1‖⁻¹ * T.symm x.1 v = ‖T.symm x.1‖⁻¹
      rw [← Finset.mul_sum, h1, mul_one]
    refine Subtype.ext ?_
    change T ((∑ v, (‖T.symm x.1‖⁻¹ • T.symm x.1) v)⁻¹ • ‖T.symm x.1‖⁻¹ • T.symm x.1) = x.1
    rw [h, smul_smul, inv_mul_cancel₀ hn, one_smul, T.apply_symm_apply]
  continuous_toFun := by
    have h1 : Continuous fun y : L.space ↦ ∑ v, y.1 v := continuous_finsetSum _ fun v _ ↦
      (continuous_apply v).comp continuous_subtypeVal
    have h2 : Continuous fun y : L.space ↦ (∑ v, y.1 v)⁻¹ • y.1 :=
      (h1.inv₀ fun y ↦ (sum_pos_of_mem_space y.2).ne').smul continuous_subtypeVal
    exact (T.continuous.comp h2).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun x : (L.realize T).space ↦ T.symm x.1 :=
      T.symm.continuous.comp continuous_subtypeVal
    have h2 : Continuous fun x : (L.realize T).space ↦ ‖T.symm x.1‖⁻¹ • T.symm x.1 :=
      (h1.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (symm_ne_zero x.2)).smul h1
    exact h2.subtype_mk _

/-- **Every finite complex is homeomorphic to the space of a finite simplicial complex in some
`ℝᵈ`.** -/
theorem exists_homeomorph_geometric (L : FinComplex V) :
    ∃ (d : ℕ) (X : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))),
      X.faces.Finite ∧ Nonempty (L.space ≃ₜ X.space) := by
  have h : Module.finrank ℝ (V → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card V))) := by
    rw [Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin]
  exact ⟨Fintype.card V, L.realize (ContinuousLinearEquiv.ofFinrankEq h),
    L.finite_faces_realize _, ⟨L.homeomorph _⟩⟩

end FinComplex

end

end DegreeOneSelfMap.Construction
