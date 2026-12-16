import GroupApproximation.HomotopyDomination.Statement

/-!
# Finite polyhedra are compact ANRs

`BorsukQuestion` is about compact ANRs and `PolyhedraAnswer` is about finite polyhedra.  This file
closes the gap: the space of a finite simplicial complex is a compact ANR (`isCompactANR_space`), so
`PolyhedraAnswer` answers the question with no (`not_borsukQuestion_of_polyhedraAnswer`).

The fact is classical.  The proof here is one formula.  Let `K` be a finite complex whose vertices
lie in the finite set `V`.

* A point of `K` has barycentric coordinates `y : V → ℝ`.  They depend continuously on the point,
  because the coordinates of all points form a compact set (`weights`) that is mapped bijectively
  onto the Hausdorff space `K`.
* Let `K` be closed in a metrizable space `Z`.  By Tietze the coordinates extend to `Z`, and by
  taking absolute values they stay nonnegative.
* For `y ≥ 0` let `defect y` be the sum of `min_{v ∈ s} y v` over all sets `s` of vertices that do
  not span a face.  It is `0` on `K`.  The vertices with `y v > defect y` span a face, for otherwise
  the least of their coordinates would be one of the summands.
* So `push y v = max (y v - defect y) 0`, divided by its sum, gives a point of `K` wherever the sum
  is positive.  This is an open set that contains `K`, and on `K` nothing changes.
-/

namespace GroupApproximation.HomotopyDomination

open Topology Geometry

/-! ## The defect -/

section Defect

variable {ι : Type*} (N : Finset (Finset ι))

/-- The sum, over the sets `s` in `N`, of the smallest coordinate in `s`.  The empty set counts
`0`. -/
noncomputable def defect (y : ι → ℝ) : ℝ :=
  ∑ s ∈ N, if h : s.Nonempty then s.inf' h y else 0

theorem continuous_defect : Continuous (defect N) := by
  unfold defect
  refine continuous_finset_sum _ fun s _ ↦ ?_
  by_cases h : s.Nonempty
  · simp only [dif_pos h]
    exact Continuous.finset_inf'_apply h fun i _ ↦ continuous_apply i
  · simp only [dif_neg h]
    exact continuous_const

variable {N} {y : ι → ℝ}

/-- Every nonempty set in `N` has a coordinate that is at most the defect. -/
theorem exists_le_defect (hy : 0 ≤ y) {s : Finset ι} (hs : s ∈ N) (h : s.Nonempty) :
    ∃ i ∈ s, y i ≤ defect N y := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image y h
  refine ⟨i, hi, (Finset.le_inf' h y hmin).trans ?_⟩
  have hterm : ∀ t ∈ N, 0 ≤ if h : t.Nonempty then t.inf' h y else 0 := by
    intro t _
    split_ifs with ht
    · exact Finset.le_inf' ht y fun j _ ↦ hy j
    · exact le_rfl
  have hle := Finset.single_le_sum hterm hs
  rw [dif_pos h] at hle
  exact hle

/-- The defect vanishes if every nonempty set in `N` has a coordinate that is `0`. -/
theorem defect_eq_zero (hy : 0 ≤ y) (h0 : ∀ s ∈ N, s.Nonempty → ∃ i ∈ s, y i = 0) :
    defect N y = 0 := by
  unfold defect
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hi0⟩ := h0 s hs h
    rw [dif_pos h]
    exact le_antisymm ((Finset.inf'_le y hi).trans_eq hi0) (Finset.le_inf' h y fun j _ ↦ hy j)
  · rw [dif_neg h]

end Defect

/-! ## Barycentric coordinates -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point with the coordinates `y`. -/
noncomputable def point (V : Finset E) (y : V → ℝ) : E := ∑ v : V, y v • (v : E)

theorem continuous_point (V : Finset E) : Continuous (point V) := by
  unfold point
  exact continuous_finset_sum _ fun v _ ↦ (continuous_apply v).smul continuous_const

/-- The coordinates of the points of `K`: nonnegative, with sum `1`, and `0` outside a face. -/
def weights (K : SimplicialComplex ℝ E) (V : Finset E) : Set (V → ℝ) :=
  ⋃ s ∈ K.faces, {y | 0 ≤ y ∧ ∑ v, y v = 1 ∧ ∀ v : V, (v : E) ∉ s → y v = 0}

variable {K : SimplicialComplex ℝ E} {V : Finset E}

theorem mem_weights {y : V → ℝ} : y ∈ weights K V ↔
    ∃ s ∈ K.faces, 0 ≤ y ∧ ∑ v, y v = 1 ∧ ∀ v : V, (v : E) ∉ s → y v = 0 := by
  simp only [weights, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]

/-- A finite complex has a finite set that contains all vertices. -/
theorem exists_vertices (hK : K.faces.Finite) : ∃ V : Finset E, ∀ s ∈ K.faces, s ⊆ V := by
  classical
  exact ⟨hK.toFinset.biUnion id, fun s hs ↦
    Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hs)⟩

theorem isCompact_weights (hK : K.faces.Finite) : IsCompact (weights K V) := by
  have hclosed : IsClosed (weights K V) := by
    refine hK.isClosed_biUnion fun s _ ↦ ?_
    have h1 : IsClosed {y : V → ℝ | 0 ≤ y} := isClosed_le continuous_const continuous_id
    have h2 : IsClosed {y : V → ℝ | ∑ v, y v = 1} :=
      isClosed_eq (continuous_finset_sum _ fun v _ ↦ continuous_apply v) continuous_const
    have h3 : IsClosed {y : V → ℝ | ∀ v : V, (v : E) ∉ s → y v = 0} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply v) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : weights K V ⊆ Set.Icc 0 1 := by
    intro y hy
    obtain ⟨_, _, h0, h1, _⟩ := mem_weights.1 hy
    refine ⟨h0, fun v ↦ ?_⟩
    have hle : y v ≤ ∑ w, y w := Finset.single_le_sum (fun w _ ↦ h0 w) (Finset.mem_univ v)
    exact hle.trans_eq h1
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- Coordinates that vanish outside `s` give a point in the convex hull of `s`. -/
theorem point_mem_convexHull {s : Finset E} (hs : s.Nonempty) {y : V → ℝ} (h0 : 0 ≤ y)
    (h1 : ∑ v, y v = 1) (h : ∀ v : V, (v : E) ∉ s → y v = 0) :
    point V y ∈ convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨p, hp⟩ := hs
  have hpoint : point V y = ∑ v : V, y v • (if (v : E) ∈ s then (v : E) else p) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rfl
    · rw [h v hv, zero_smul, zero_smul]
  rw [hpoint]
  refine (convex_convexHull ℝ (s : Set E)).sum_mem (fun v _ ↦ h0 v) h1 fun v _ ↦
    subset_convexHull ℝ _ ?_
  split_ifs with hv
  · exact Finset.mem_coe.2 hv
  · exact Finset.mem_coe.2 hp

/-- The coordinates in `weights K V` give points of the complex. -/
theorem point_mem_space {y : V → ℝ} (hy : y ∈ weights K V) : point V y ∈ K.space := by
  obtain ⟨s, hs, h0, h1, h⟩ := mem_weights.1 hy
  exact SimplicialComplex.convexHull_subset_space hs
    (point_mem_convexHull (SimplicialComplex.nonempty_of_mem_faces hs) h0 h1 h)

/-- A point in the convex hull of `s ⊆ V` has coordinates that vanish outside `s`. -/
theorem exists_coordinates_of_mem_convexHull {s : Finset E} (hsV : s ⊆ V) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ y : V → ℝ, 0 ≤ y ∧ ∑ v, y v = 1 ∧ (∀ v : V, (v : E) ∉ s → y v = 0) ∧ point V y = x := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  refine ⟨fun v ↦ if (v : E) ∈ s then w v else 0, fun v ↦ ?_, ?_, fun v hv ↦ if_neg hv, ?_⟩
  · change (0 : ℝ) ≤ if (v : E) ∈ s then w v else 0
    split_ifs with hv
    · exact hw0 v hv
    · exact le_rfl
  · rw [Finset.sum_coe_sort V fun v ↦ if v ∈ s then w v else 0, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hsV, hw1]
  · have hterm : ∀ v : V, (if (v : E) ∈ s then w v else 0) • (v : E) =
        if (v : E) ∈ s then w v • (v : E) else 0 := by
      intro v
      split_ifs
      · rfl
      · exact zero_smul ℝ _
    unfold point
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v,
      Finset.sum_coe_sort V fun v ↦ if v ∈ s then w v • v else 0, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hsV, hwx]

/-- Coordinates that vanish outside one face `s` are determined by the point. -/
theorem eq_of_point_eq {s : Finset E} (hs : s ∈ K.faces) (hsV : s ⊆ V) {y z : V → ℝ}
    (hy1 : ∑ v, y v = 1) (hz1 : ∑ v, z v = 1) (hy : ∀ v : V, (v : E) ∉ s → y v = 0)
    (hz : ∀ v : V, (v : E) ∉ s → z v = 0) (h : point V y = point V z) : y = z := by
  let j : s → V := fun e ↦ ⟨e, hsV e.2⟩
  have hj : Function.Injective j := fun a b hab ↦ Subtype.ext (congrArg (fun v : V ↦ (v : E)) hab)
  have hout : ∀ v : V, v ∉ Set.range j → (v : E) ∉ s := fun v hv hvs ↦ hv ⟨⟨v, hvs⟩, rfl⟩
  have hsum : ∑ e : s, (y (j e) - z (j e)) = 0 := by
    rw [Fintype.sum_of_injective j hj (fun e ↦ y (j e) - z (j e)) (fun v ↦ y v - z v)
      (fun v hv ↦ by rw [hy v (hout v hv), hz v (hout v hv), sub_zero]) fun _ ↦ rfl,
      Finset.sum_sub_distrib, hy1, hz1, sub_self]
  have hvec : ∑ e : s, (y (j e) - z (j e)) • (e : E) = 0 := by
    rw [Fintype.sum_of_injective j hj (fun e ↦ (y (j e) - z (j e)) • (e : E))
      (fun v ↦ (y v - z v) • (v : E))
      (fun v hv ↦ by rw [hy v (hout v hv), hz v (hout v hv), sub_zero, zero_smul]) fun _ ↦ rfl]
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  have hzero := affineIndependent_iff.1 (K.indep hs) Finset.univ _ hsum hvec
  funext v
  by_cases hv : (v : E) ∈ s
  · exact sub_eq_zero.1 (hzero ⟨v, hv⟩ (Finset.mem_univ _))
  · rw [hy v hv, hz v hv]

/-- The coordinates of a point of the complex are unique. -/
theorem point_injOn (hV : ∀ s ∈ K.faces, s ⊆ V) : Set.InjOn (point V) (weights K V) := by
  classical
  intro y hy z hz hyz
  obtain ⟨s, hs, hy0, hy1, hys⟩ := mem_weights.1 hy
  obtain ⟨t, ht, hz0, hz1, hzt⟩ := mem_weights.1 hz
  have hxs := point_mem_convexHull (SimplicialComplex.nonempty_of_mem_faces hs) hy0 hy1 hys
  have hxt := point_mem_convexHull (SimplicialComplex.nonempty_of_mem_faces ht) hz0 hz1 hzt
  rw [← hyz] at hxt
  have hx := K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  rw [← Finset.coe_inter] at hx
  obtain ⟨w, _, hw1, hwst, hwx⟩ :=
    exists_coordinates_of_mem_convexHull (Finset.inter_subset_left.trans (hV s hs)) hx
  have hws : ∀ v : V, (v : E) ∉ s → w v = 0 := fun v hv ↦
    hwst v fun h ↦ hv (Finset.mem_inter.1 h).1
  have hwt : ∀ v : V, (v : E) ∉ t → w v = 0 := fun v hv ↦
    hwst v fun h ↦ hv (Finset.mem_inter.1 h).2
  have hyw : y = w := eq_of_point_eq hs (hV s hs) hy1 hw1 hys hws hwx.symm
  have hzw : z = w := eq_of_point_eq ht (hV t ht) hz1 hw1 hzt hwt (hyz.symm.trans hwx.symm)
  exact hyw.trans hzw.symm

/-- Barycentric coordinates, as a continuous map on the space of a finite complex. -/
theorem exists_coordinates (hK : K.faces.Finite) (hV : ∀ s ∈ K.faces, s ⊆ V) :
    ∃ b : C(K.space, V → ℝ), ∀ x, b x ∈ weights K V ∧ point V (b x) = x := by
  have : CompactSpace (weights K V) := isCompact_iff_compactSpace.1 (isCompact_weights hK)
  let f : weights K V → K.space := fun y ↦ ⟨point V y, point_mem_space y.2⟩
  have hf : Continuous f := ((continuous_point V).comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective f := by
    constructor
    · intro y z hyz
      have h := congrArg (fun p : K.space ↦ (p : E)) hyz
      exact Subtype.ext (point_injOn hV y.2 z.2 h)
    · intro x
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 x.2
      obtain ⟨y, h0, h1, h2, hyx⟩ := exists_coordinates_of_mem_convexHull (hV s hs) hxs
      exact ⟨⟨y, mem_weights.2 ⟨s, hs, h0, h1, h2⟩⟩, Subtype.ext hyx⟩
  let e : weights K V ≃ₜ K.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  refine ⟨⟨fun x ↦ (e.symm x : V → ℝ), continuous_subtype_val.comp e.symm.continuous⟩,
    fun x ↦ ⟨(e.symm x).2, ?_⟩⟩
  have h : f (e.symm x) = x := e.apply_symm_apply x
  have h' := congrArg (fun p : K.space ↦ (p : E)) h
  exact h'

end Coordinates

/-! ## The retraction -/

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
  (V : Finset E)

open Classical in
/-- The sets of vertices that do not span a face. -/
noncomputable def nonfaces : Finset (Finset V) :=
  Finset.univ.filter fun s ↦ s.map (Function.Embedding.subtype (· ∈ V)) ∉ K.faces

/-- Subtract the defect from all coordinates and cut off at `0`. -/
noncomputable def push (y : V → ℝ) : V → ℝ := fun v ↦ max (y v - defect (nonfaces K V) y) 0

theorem continuous_push : Continuous (push K V) :=
  continuous_pi fun v ↦
    ((continuous_apply v).sub (continuous_defect (nonfaces K V))).max continuous_const

variable {K V}

theorem mem_nonfaces {s : Finset V} :
    s ∈ nonfaces K V ↔ s.map (Function.Embedding.subtype (· ∈ V)) ∉ K.faces := by
  simp only [nonfaces, Finset.mem_filter, Finset.mem_univ, true_and]

/-- On the coordinates of points of `K` nothing changes. -/
theorem push_eq_self {y : V → ℝ} (hy : y ∈ weights K V) : push K V y = y := by
  obtain ⟨s, hs, h0, _, h⟩ := mem_weights.1 hy
  have hdefect : defect (nonfaces K V) y = 0 := by
    refine defect_eq_zero h0 fun t ht htne ↦ ?_
    by_contra hcon
    refine mem_nonfaces.1 ht
      (SimplicialComplex.down_closed hs ?_ (Finset.map_nonempty.2 htne))
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 he
    by_contra hvs
    exact hcon ⟨v, hv, h v hvs⟩
  funext v
  have h0v : (0 : ℝ) ≤ y v := h0 v
  unfold push
  rw [hdefect, sub_zero, max_eq_left h0v]

/-- Where the sum is positive, the pushed coordinates can be normalized, and they belong to a
point of `K`. -/
theorem normalize_push_mem_weights {y : V → ℝ} (hy : 0 ≤ y) (hpos : 0 < ∑ v, push K V y v) :
    (∑ v, push K V y v)⁻¹ • push K V y ∈ weights K V := by
  classical
  have hpush : ∀ v, 0 ≤ push K V y v := fun v ↦ le_max_right _ _
  let s : Finset V := Finset.univ.filter fun v ↦ push K V y v ≠ 0
  have hs : s.Nonempty := by
    by_contra hcon
    refine hpos.ne' (Finset.sum_eq_zero fun v _ ↦ ?_)
    by_contra hv
    exact hcon ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  have hface : s.map (Function.Embedding.subtype (· ∈ V)) ∈ K.faces := by
    by_contra hcon
    obtain ⟨v, hv, hle⟩ := exists_le_defect hy (mem_nonfaces.2 hcon) hs
    exact (Finset.mem_filter.1 hv).2 (max_eq_right (sub_nonpos.2 hle))
  refine mem_weights.2 ⟨_, hface, fun v ↦ mul_nonneg (inv_nonneg.2 hpos.le) (hpush v), ?_,
    fun v hv ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · have hv0 : push K V y v = 0 := by
      by_contra hne
      exact hv (Finset.mem_map.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hne⟩, rfl⟩)
    rw [Pi.smul_apply, hv0, smul_zero]

end Retraction

/-! ## The theorem -/

/-- **Finite polyhedra are compact ANRs.** -/
theorem isCompactANR_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) : IsCompactANR K.space := by
  obtain ⟨V, hV⟩ := exists_vertices hK
  obtain ⟨b, hb⟩ := exists_coordinates hK hV
  have hcompact : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  refine ⟨isCompact_iff_compactSpace.1 hcompact, inferInstance, fun Z _ _ i hi ↦ ?_⟩
  have : NormalSpace Z := by
    letI := TopologicalSpace.metrizableSpaceMetric Z
    infer_instance
  obtain ⟨g, hg⟩ := b.exists_extension' hi
  let c : Z → V → ℝ := fun z v ↦ |g z v|
  have hc : Continuous c :=
    continuous_pi fun v ↦ ((continuous_apply v).comp g.continuous).abs
  have hc0 : ∀ z, 0 ≤ c z := fun z v ↦ abs_nonneg (g z v)
  have hci : ∀ x, c (i x) = b x := by
    intro x
    obtain ⟨_, _, h0, _, _⟩ := mem_weights.1 (hb x).1
    have h : g (i x) = b x := congrFun hg x
    funext v
    exact (congrArg (fun y : V → ℝ ↦ |y v|) h).trans (abs_of_nonneg (h0 v))
  have hp : Continuous fun z ↦ push K V (c z) := (continuous_push K V).comp hc
  let S : Z → ℝ := fun z ↦ ∑ v, push K V (c z) v
  have hS : Continuous S := continuous_finset_sum _ fun v _ ↦ (continuous_apply v).comp hp
  have hpi : ∀ x, push K V (c (i x)) = b x := fun x ↦ by rw [hci x, push_eq_self (hb x).1]
  have hSi : ∀ x, S (i x) = 1 := by
    intro x
    obtain ⟨_, _, _, h1, _⟩ := mem_weights.1 (hb x).1
    exact (congrArg (fun y : V → ℝ ↦ ∑ v, y v) (hpi x)).trans h1
  have hW : ∀ z : {z | 0 < S z}, 0 < S z := fun z ↦ z.2
  have hρ : Continuous fun z : {z | 0 < S z} ↦ point V ((S z)⁻¹ • push K V (c z)) :=
    (continuous_point V).comp
      (((hS.comp continuous_subtype_val).inv₀ fun z ↦ (hW z).ne').smul
        (hp.comp continuous_subtype_val))
  refine ⟨{z | 0 < S z}, ⟨fun z ↦ ⟨point V ((S z)⁻¹ • push K V (c z)),
    point_mem_space (normalize_push_mem_weights (hc0 z) (hW z))⟩, hρ.subtype_mk _⟩,
    isOpen_lt continuous_const hS, ?_, fun x _ ↦ Subtype.ext ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h1 : 0 < S (i x) := by
      rw [hSi x]
      exact zero_lt_one
    exact h1
  · have hval : point V ((S (i x))⁻¹ • push K V (c (i x))) = x := by
      rw [hSi x, hpi x, inv_one, one_smul]
      exact (hb x).2
    exact hval

/-- Being a compact ANR is a topological property. -/
theorem IsCompactANR.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsCompactANR X) (e : X ≃ₜ Y) : IsCompactANR Y := by
  have := h.compact
  have := h.metrizable
  refine ⟨e.compactSpace, e.symm.isEmbedding.metrizableSpace, fun Z _ _ i hi ↦ ?_⟩
  obtain ⟨W, ρ, hW, hsub, hρ⟩ := h.retract Z (i ∘ e) (hi.comp e.isClosedEmbedding)
  refine ⟨W, (e : C(X, Y)).comp ρ, hW, ?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    have h1 : i (e (e.symm y)) ∈ W := hsub (Set.mem_range_self (e.symm y))
    rw [e.apply_symm_apply] at h1
    exact h1
  · have h1 : i (e (e.symm y)) ∈ W := by
      rw [e.apply_symm_apply]
      exact hy
    have h2 : ρ ⟨i (e (e.symm y)), h1⟩ = e.symm y := hρ (e.symm y) h1
    have h3 : (⟨i (e (e.symm y)), h1⟩ : W) = ⟨i y, hy⟩ :=
      Subtype.ext (congrArg i (e.apply_symm_apply y))
    rw [h3] at h2
    exact (congrArg e h2).trans (e.apply_symm_apply y)

/-- Two finite polyhedra that dominate each other and are not homotopy equivalent answer Borsuk's
question with no. -/
theorem not_borsukQuestion_of_polyhedraAnswer (h : PolyhedraAnswer) : ¬ BorsukQuestion := by
  obtain ⟨_, _, K, L, hK, hL, _, _, hKL, hLK, hne⟩ := h
  intro hB
  obtain ⟨e⟩ := hB K.space L.space (isCompactANR_space K hK) (isCompactANR_space L hL) hKL hLK
  exact hne.false e

end GroupApproximation.HomotopyDomination
