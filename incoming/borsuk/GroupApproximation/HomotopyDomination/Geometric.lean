import GroupApproximation.HomotopyDomination.Retract

/-!
# Finite complexes as polyhedra in `ℝⁿ`

`L.space` consists of functions on the vertices with largest value `1`.  Mathlib's
`Geometry.SimplicialComplex` is a set of simplices in a vector space.  Here the vertices of `L` go
to the standard basis of `ℝⁿ`, where `n` is the number of vertices, and a face goes to the convex
hull of its vertices.  Division by the sum of all values takes `L.space` homeomorphically to the
union of these simplices (`exists_geometric`).
-/

namespace GroupApproximation.HomotopyDomination

open Topology HopfDegreeOne

namespace Geom

/-- The space `ℝⁿ`, where `n` is the number of elements of `V`. -/
abbrev Eu (V : Type) [Fintype V] : Type := EuclideanSpace ℝ (Fin (Fintype.card V))

variable {V : Type} [Fintype V]

/-! ## Vertices and coordinates -/

/-- The vertex `v` as a vector of the standard basis. -/
noncomputable def vertex : V ↪ Eu V where
  toFun v := EuclideanSpace.basisFun (Fin (Fintype.card V)) ℝ (Fintype.equivFin V v)
  inj' := by
    have h := (EuclideanSpace.basisFun (Fin (Fintype.card V)) ℝ).orthonormal.linearIndependent
    exact h.injective.comp (Fintype.equivFin V).injective

/-- The coordinate that belongs to the vertex `v`. -/
noncomputable def coord (v : V) : Eu V →L[ℝ] ℝ := EuclideanSpace.proj (Fintype.equivFin V v)

theorem coord_apply (v : V) (y : Eu V) : coord v y = y (Fintype.equivFin V v) := rfl

theorem coord_vertex [DecidableEq V] (v w : V) :
    coord v (vertex w) = if v = w then (1 : ℝ) else 0 := by
  change EuclideanSpace.basisFun (Fin (Fintype.card V)) ℝ (Fintype.equivFin V w)
    (Fintype.equivFin V v) = _
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  by_cases h : v = w
  · rw [if_pos h, if_pos (congrArg _ h)]
  · rw [if_neg h, if_neg fun h' ↦ h ((Fintype.equivFin V).injective h')]

theorem ext_coord {y z : Eu V} (h : ∀ v, coord v y = coord v z) : y = z := by
  refine PiLp.ext fun j ↦ ?_
  have h1 := h ((Fintype.equivFin V).symm j)
  rwa [coord_apply, coord_apply, Equiv.apply_symm_apply] at h1

theorem coord_sum (s : Finset V) (a : V → ℝ) (w : V) (hw : w ∉ s → a w = 0) :
    coord w (∑ v ∈ s, a v • vertex v) = a w := by
  classical
  have h1 : ∀ v, coord w (a v • vertex v) = if w = v then a v else 0 := by
    intro v
    rw [map_smul, coord_vertex, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [map_sum, Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_ite_eq]
  by_cases h : w ∈ s
  · rw [if_pos h]
  · rw [if_neg h, hw h]

theorem affineIndependent_map (t : Finset V) :
    AffineIndependent ℝ ((↑) : (t.map vertex : Finset (Eu V)) → Eu V) := by
  have h1 : AffineIndependent ℝ (vertex : V → Eu V) :=
    ((EuclideanSpace.basisFun (Fin (Fintype.card V)) ℝ).orthonormal.linearIndependent.comp
      (Fintype.equivFin V) (Fintype.equivFin V).injective).affineIndependent
  have h2 : ((t.map vertex : Finset (Eu V)) : Set (Eu V)) ⊆ Set.range (vertex : V → Eu V) := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    exact ⟨v, rfl⟩
  have h3 : AffineIndependent ℝ
      (fun x ↦ x : ((t.map vertex : Finset (Eu V)) : Set (Eu V)) → Eu V) := h1.range.mono h2
  exact h3

/-! ## The simplex of a set of vertices -/

/-- The points of the simplex with vertices `s`, by their coordinates. -/
theorem mem_simplex (s : Finset V) (y : Eu V) :
    y ∈ convexHull ℝ ((s.map vertex : Finset (Eu V)) : Set (Eu V)) ↔
      (∀ v, 0 ≤ coord v y) ∧ ∑ v, coord v y = 1 ∧ ∀ v, v ∉ s → coord v y = 0 := by
  classical
  constructor
  · intro hy
    have hC : Convex ℝ {y : Eu V | (∀ v, 0 ≤ coord v y) ∧ ∑ v, coord v y = 1 ∧
        ∀ v, v ∉ s → coord v y = 0} := by
      intro y hy z hz a b ha hb hab
      have h : ∀ v, coord v (a • y + b • z) = a * coord v y + b * coord v z := by
        intro v
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine ⟨fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
      · rw [h]
        exact add_nonneg (mul_nonneg ha (hy.1 v)) (mul_nonneg hb (hz.1 v))
      · rw [Finset.sum_congr rfl fun v _ ↦ h v, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hy.2.1, hz.2.1, mul_one, mul_one, hab]
      · rw [h, hy.2.2 v hv, hz.2.2 v hv, mul_zero, mul_zero, add_zero]
    refine convexHull_min ?_ hC hy
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    refine ⟨fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
    · rw [coord_vertex]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · rw [Finset.sum_congr rfl fun v _ ↦ coord_vertex v w, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ w)]
    · rw [coord_vertex, if_neg fun h ↦ hv (h ▸ hw)]
  · rintro ⟨h0, h1, h2⟩
    have h3 : ∑ v ∈ s, coord v y • vertex v = y :=
      ext_coord fun w ↦ coord_sum s (fun v ↦ coord v y) w (h2 w)
    have h4 : ∑ v ∈ s, coord v y = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ h2 v hv).trans h1
    have h5 := (convex_convexHull ℝ ((s.map vertex : Finset (Eu V)) : Set (Eu V))).sum_mem
      (t := s) (w := fun v ↦ coord v y) (z := fun v ↦ vertex v) (fun v _ ↦ h0 v) h4
      fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_map_of_mem vertex hv))
    rwa [h3] at h5

variable (L : FinComplex V)

/-- The simplices of the faces of `L`. -/
noncomputable def complex : Geometry.SimplicialComplex ℝ (Eu V) where
  faces := {t | t.Nonempty ∧ ∃ s ∈ L.faces, t = s.map vertex}
  isRelLowerSet_faces := by
    rintro t ⟨ht, s, hs, rfl⟩
    refine ⟨ht, fun t' ht' hne ↦ ⟨hne, ?_⟩⟩
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht'
    exact ⟨u, L.down_closed hs hu, rfl⟩
  indep := @fun t ht ↦ by
    obtain ⟨-, s, -, rfl⟩ := ht
    exact affineIndependent_map s
  inter_subset_convexHull := @fun t t' ht ht' ↦ by
    obtain ⟨-, s, -, rfl⟩ := ht
    obtain ⟨-, s', -, rfl⟩ := ht'
    exact ((affineIndependent_map (Finset.univ : Finset V)).convexHull_inter
      (Finset.map_subset_map.mpr (Finset.subset_univ s))
      (Finset.map_subset_map.mpr (Finset.subset_univ s'))).symm.subset

theorem finite_faces : (complex L).faces.Finite := by
  refine ((Set.toFinite L.faces).image fun s ↦ s.map vertex).subset ?_
  rintro _ ⟨-, s, hs, rfl⟩
  exact ⟨s, hs, rfl⟩

/-! ## The homeomorphism -/

theorem total_pos {x : V → ℝ} (hx : x ∈ L.space) : 0 < ∑ v, x v := by
  obtain ⟨h0, ⟨v, hv⟩, -⟩ := hx
  exact Finset.sum_pos' (fun w _ ↦ (h0 w).1) ⟨v, Finset.mem_univ v, by rw [hv]; exact one_pos⟩

/-- Division by the sum of all values. -/
noncomputable def toEu (x : L.space) : Eu V := ∑ v, (x.1 v / ∑ w, x.1 w) • vertex v

theorem coord_toEu (x : L.space) (v : V) : coord v (toEu L x) = x.1 v / ∑ w, x.1 w :=
  coord_sum Finset.univ (fun v ↦ x.1 v / ∑ w, x.1 w) v fun h ↦ absurd (Finset.mem_univ v) h

theorem continuous_toEu : Continuous (toEu L) := by
  have h : ∀ v, Continuous fun x : L.space ↦ x.1 v := fun v ↦
    (continuous_apply v).comp continuous_subtype_val
  exact continuous_finset_sum _ fun v _ ↦ ((h v).div (continuous_finset_sum _ fun w _ ↦ h w)
    fun x ↦ (total_pos L x.2).ne').smul continuous_const

theorem injective_toEu : Function.Injective (toEu L) := by
  intro x y hxy
  have hx := total_pos L x.2
  have hy := total_pos L y.2
  have h : ∀ v, x.1 v / ∑ w, x.1 w = y.1 v / ∑ w, y.1 w := fun v ↦ by
    rw [← coord_toEu, ← coord_toEu, hxy]
  have hT : ∑ w, x.1 w = ∑ w, y.1 w := by
    obtain ⟨v, hv⟩ := x.2.2.1
    obtain ⟨w, hw⟩ := y.2.2.1
    have h1 := h v
    have h2 := h w
    rw [hv] at h1
    rw [hw] at h2
    have h3 : 1 / ∑ w, x.1 w ≤ 1 / ∑ w, y.1 w := by
      rw [h1]
      exact (div_le_div_iff_of_pos_right hy).mpr (y.2.1 v).2
    have h4 : 1 / ∑ w, y.1 w ≤ 1 / ∑ w, x.1 w := by
      rw [← h2]
      exact (div_le_div_iff_of_pos_right hx).mpr (x.2.1 w).2
    exact le_antisymm ((one_div_le_one_div hy hx).mp h4) ((one_div_le_one_div hx hy).mp h3)
  refine Subtype.ext (funext fun v ↦ ?_)
  have h1 := h v
  rw [hT] at h1
  exact (div_left_inj' hy.ne').mp h1

theorem range_toEu : Set.range (toEu L) = (complex L).space := by
  ext y
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hT := total_pos L x.2
    obtain ⟨v, hv⟩ := x.2.2.1
    obtain ⟨s, hs, hsx⟩ := x.2.2.2
    have hvs : v ∈ s := hsx v (by rw [hv]; exact one_pos)
    refine ⟨s.map vertex, ⟨⟨vertex v, Finset.mem_map_of_mem vertex hvs⟩, s, hs, rfl⟩,
      (mem_simplex s _).mpr ⟨fun w ↦ ?_, ?_, fun w hw ↦ ?_⟩⟩
    · rw [coord_toEu]
      exact div_nonneg (x.2.1 w).1 hT.le
    · rw [Finset.sum_congr rfl fun w _ ↦ coord_toEu L x w, ← Finset.sum_div]
      exact div_self hT.ne'
    · have h1 : x.1 w = 0 := le_antisymm (not_lt.mp fun h ↦ hw (hsx w h)) (x.2.1 w).1
      rw [coord_toEu, h1, zero_div]
  · rintro ⟨_, ⟨-, s, hs, rfl⟩, hy⟩
    obtain ⟨h0, h1, h2⟩ := (mem_simplex s y).mp hy
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := fun v ↦ coord v y) (by rw [h1]; exact one_ne_zero)
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun v ↦ coord v y) hne
    have hpos : 0 < coord m y := by
      by_contra h
      have h3 : ∑ v, coord v y ≤ 0 := Finset.sum_nonpos fun v hv ↦ (hm v hv).trans (not_lt.mp h)
      rw [h1] at h3
      exact absurd h3 (not_le.mpr one_pos)
    have hx : (fun v ↦ coord v y / coord m y) ∈ L.space := by
      change (∀ v, 0 ≤ coord v y / coord m y ∧ coord v y / coord m y ≤ 1) ∧
        (∃ v, coord v y / coord m y = 1) ∧ ∃ s ∈ L.faces, ∀ v, 0 < coord v y / coord m y → v ∈ s
      refine ⟨fun v ↦ ⟨div_nonneg (h0 v) hpos.le, (div_le_one hpos).mpr (hm v (Finset.mem_univ v))⟩,
        ⟨m, div_self hpos.ne'⟩, s, hs, fun v hv ↦ ?_⟩
      by_contra hvs
      rw [h2 v hvs, zero_div] at hv
      exact lt_irrefl _ hv
    refine ⟨⟨_, hx⟩, ext_coord fun v ↦ ?_⟩
    rw [coord_toEu]
    change coord v y / coord m y / ∑ w, coord w y / coord m y = coord v y
    rw [← Finset.sum_div, h1, div_div_div_cancel_right₀ hpos.ne', div_one]

end Geom

open Geom in
/-- **A finite complex is homeomorphic to a finite polyhedron in some `ℝⁿ`.** -/
theorem exists_geometric {V : Type} [Fintype V] (L : FinComplex V) :
    ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
      K.faces.Finite ∧ Nonempty (L.space ≃ₜ K.space) := by
  have : CompactSpace L.space := isCompact_iff_compactSpace.mp (FinRetract.isCompact_space L)
  exact ⟨Fintype.card V, complex L, finite_faces L,
    ⟨((continuous_toEu L).isClosedEmbedding (injective_toEu L)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_toEu L))⟩⟩

end GroupApproximation.HomotopyDomination
