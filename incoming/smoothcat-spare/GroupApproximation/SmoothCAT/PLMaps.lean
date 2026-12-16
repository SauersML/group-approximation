import GroupApproximation.SmoothCAT.Parts

/-!
# Tools for piecewise linear maps and finite complexes

* `IsPiecewiseAffineOn.comp`, `IsPLHomeo.trans`: compositions.
* `IsPiecewiseAffineOn.exists_finset`: on a compact set finitely many affine maps are enough.
* `Cx.isCompact_space`: the realization of a finite complex is compact.
* `joinMap f`: the map `(y, z) ↦ (y, |z| f (z / |z|))`, where `|z|` is the sum of the coordinates of
  `z`, and `(y, 0) ↦ (y, 0)`. It extends a map `f` between two complexes to a map between cones over
  joins. If `f` is a piecewise linear homeomorphism, then so is `joinMap f` (`isPLHomeo_joinMap`).
-/

open scoped Topology

noncomputable section

namespace SmoothCAT

/-! ### Faces -/

section Faces

variable {V : Type*}

theorem Cx.face_nonempty (K : Cx V) {s : Finset V} (h : s ∈ K.faces) : s.Nonempty :=
  (K.isRelLowerSet_faces h).1

theorem Cx.face_mono (K : Cx V) {s t : Finset V} (h : s ∈ K.faces) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ K.faces :=
  (K.isRelLowerSet_faces h).2 hts ht

/-- The realization of a finite complex is compact. -/
theorem Cx.isCompact_space [Fintype V] (K : Cx V) : IsCompact K.space := by
  have e : K.space = stdSimplex ℝ V ∩ ⋃ s ∈ K.faces, {x : V → ℝ | ∀ v, v ∉ s → x v = 0} := by
    ext x
    constructor
    · rintro ⟨h1, h2, s, hs, h3⟩
      exact ⟨⟨h1, h2⟩, Set.mem_biUnion hs fun v hv => not_not.1 fun h => hv (h3 v h)⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      obtain ⟨s, hs, h3⟩ := Set.mem_iUnion₂.1 h
      exact ⟨h1, h2, s, hs, fun v hv => not_not.1 fun h => hv (h3 v h)⟩
  have cl : ∀ s : Finset V, IsClosed {x : V → ℝ | ∀ v, v ∉ s → x v = 0} := by
    intro s
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  rw [e]
  exact (isCompact_stdSimplex ℝ V).inter_right
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun s _ => cl s)

end Faces

/-! ### Piecewise affine maps -/

section PiecewiseAffine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem IsPiecewiseAffineOn.mono {f : E → F} {s t : Set E} (h : IsPiecewiseAffineOn f s)
    (hts : t ⊆ s) : IsPiecewiseAffineOn f t := by
  refine ⟨h.1.mono hts, fun x hx => ?_⟩
  obtain ⟨N, hN, A, hA⟩ := h.2 x (hts hx)
  exact ⟨N, hN, A, fun y hy => hA y ⟨hy.1, hts hy.2⟩⟩

theorem IsPiecewiseAffineOn.comp {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    (hg : IsPiecewiseAffineOn g t) (hf : IsPiecewiseAffineOn f s) (h : Set.MapsTo f s t) :
    IsPiecewiseAffineOn (g ∘ f) s := by
  classical
  refine ⟨hg.1.comp hf.1 h, fun x hx => ?_⟩
  obtain ⟨N, hN, A, hA⟩ := hf.2 x hx
  obtain ⟨N', hN', B, hB⟩ := hg.2 (f x) (h hx)
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hf.1 x hx).preimage_mem_nhdsWithin hN')
  refine ⟨N ∩ U, Filter.inter_mem hN hU, Finset.image₂ AffineMap.comp B A, ?_⟩
  rintro y ⟨⟨hy1, hy2⟩, hys⟩
  obtain ⟨a, ha, e⟩ := hA y ⟨hy1, hys⟩
  obtain ⟨b, hb, e'⟩ := hB (f y) ⟨hUs ⟨hy2, hys⟩, h hys⟩
  refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
  show g (f y) = b (a y)
  rw [← e]
  exact e'

/-- On a compact set finitely many affine maps are enough. -/
theorem IsPiecewiseAffineOn.exists_finset {f : E → F} {s : Set E} (h : IsPiecewiseAffineOn f s)
    (hs : IsCompact s) : ∃ A : Finset (E →ᵃ[ℝ] F), ∀ y ∈ s, ∃ a ∈ A, f y = a y := by
  classical
  have key : ∃ A : Finset (E →ᵃ[ℝ] F), ∀ y ∈ s, y ∈ s → ∃ a ∈ A, f y = a y := by
    refine hs.induction_on
      (p := fun t => ∃ A : Finset (E →ᵃ[ℝ] F), ∀ y ∈ t, y ∈ s → ∃ a ∈ A, f y = a y) ?_ ?_ ?_ ?_
    · exact ⟨∅, fun y hy => absurd hy (Set.notMem_empty y)⟩
    · rintro t t' htt ⟨A, hA⟩
      exact ⟨A, fun y hy => hA y (htt hy)⟩
    · rintro t t' ⟨A, hA⟩ ⟨B, hB⟩
      refine ⟨A ∪ B, fun y hy hys => ?_⟩
      rcases hy with hy | hy
      · obtain ⟨a, ha, e⟩ := hA y hy hys
        exact ⟨a, Finset.mem_union_left _ ha, e⟩
      · obtain ⟨a, ha, e⟩ := hB y hy hys
        exact ⟨a, Finset.mem_union_right _ ha, e⟩
    · intro x hx
      obtain ⟨N, hN, A, hA⟩ := h.2 x hx
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, A, fun y hy hys => hA y ⟨hy, hys⟩⟩
  obtain ⟨A, hA⟩ := key
  exact ⟨A, fun y hy => hA y hy hy⟩

theorem IsPLHomeo.trans {f : E → F} {g : F → E} {f' : F → G} {g' : G → F} {s : Set E} {t : Set F}
    {u : Set G} (h : IsPLHomeo f g s t) (h' : IsPLHomeo f' g' t u) :
    IsPLHomeo (f' ∘ f) (g ∘ g') s u where
  mapsTo := h'.mapsTo.comp h.mapsTo
  mapsTo_inv := h.mapsTo_inv.comp h'.mapsTo_inv
  left_inv x hx := by
    show g (g' (f' (f x))) = x
    rw [h'.left_inv _ (h.mapsTo hx), h.left_inv x hx]
  right_inv y hy := by
    show f' (f (g (g' y))) = y
    rw [h.right_inv _ (h'.mapsTo_inv hy), h'.right_inv y hy]
  affine := h'.affine.comp h.affine h.mapsTo
  affine_inv := h.affine_inv.comp h'.affine_inv h'.mapsTo_inv

end PiecewiseAffine

/-! ### The homogeneous extension of a map -/

section Homogeneous

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The sum of the coordinates. -/
def coordSum (I : Type*) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i
  map_add' x y := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem coordSum_nonneg {z : I → ℝ} (h : ∀ i, 0 ≤ z i) : 0 ≤ coordSum I z :=
  Finset.sum_nonneg fun i _ => h i

theorem eq_zero_of_coordSum {z : I → ℝ} (h : ∀ i, 0 ≤ z i) (hz : coordSum I z = 0) : z = 0 := by
  have hz' : ∑ i, z i = 0 := hz
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hz' i (Finset.mem_univ i)

theorem continuous_coordSum : Continuous (coordSum I) :=
  (coordSum I).continuous_of_finiteDimensional

theorem ne_zero_of_smul {r : ℝ} {z : I → ℝ} {i : I} (h : (r • z) i ≠ 0) : z i ≠ 0 :=
  fun e => h (by rw [Pi.smul_apply, e, smul_zero])

/-- The map `z ↦ |z| f (z / |z|)`, with `0 ↦ 0`. -/
def coneMap (f : (I → ℝ) → J → ℝ) (z : I → ℝ) : J → ℝ :=
  coordSum I z • f ((coordSum I z)⁻¹ • z)

theorem coneMap_apply (f : (I → ℝ) → J → ℝ) (z : I → ℝ) (j : J) :
    coneMap f z j = coordSum I z * f ((coordSum I z)⁻¹ • z) j := rfl

theorem coneMap_of_zero {f : (I → ℝ) → J → ℝ} {z : I → ℝ} (h : coordSum I z = 0) :
    coneMap f z = 0 := by
  show coordSum I z • f ((coordSum I z)⁻¹ • z) = 0
  rw [h, zero_smul]

theorem coneMap_coneMap {f : (I → ℝ) → J → ℝ} {g : (J → ℝ) → I → ℝ} {z : I → ℝ}
    (h : coordSum I z ≠ 0) (h1 : coordSum J (f ((coordSum I z)⁻¹ • z)) = 1)
    (h2 : g (f ((coordSum I z)⁻¹ • z)) = (coordSum I z)⁻¹ • z) : coneMap g (coneMap f z) = z := by
  have e : coordSum J (coneMap f z) = coordSum I z := by
    show coordSum J (coordSum I z • f ((coordSum I z)⁻¹ • z)) = coordSum I z
    rw [map_smul, h1, smul_eq_mul, mul_one]
  have e' : (coordSum I z)⁻¹ • coneMap f z = f ((coordSum I z)⁻¹ • z) := by
    show (coordSum I z)⁻¹ • coordSum I z • f ((coordSum I z)⁻¹ • z) = f ((coordSum I z)⁻¹ • z)
    rw [smul_smul, inv_mul_cancel₀ h, one_smul]
  show coordSum J (coneMap f z) • g ((coordSum J (coneMap f z))⁻¹ • coneMap f z) = z
  rw [e, e', h2, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- `z` is nonnegative, and it is zero or a positive multiple of a point of `C`. -/
def InCone (C : Set (I → ℝ)) (z : I → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (z = 0 ∨ coordSum I z ≠ 0 ∧ (coordSum I z)⁻¹ • z ∈ C)

theorem coneMap_bounds {f : (I → ℝ) → J → ℝ} {C : Set (I → ℝ)}
    (hb : ∀ x ∈ C, ∀ j, 0 ≤ f x j ∧ f x j ≤ 1) {z : I → ℝ} (hz : InCone C z) (j : J) :
    0 ≤ coneMap f z j ∧ coneMap f z j ≤ coordSum I z := by
  have h0 := coordSum_nonneg hz.1
  rcases hz.2 with h | ⟨-, h⟩
  · have e : coordSum I z = 0 := by rw [h, map_zero]
    have e' : coneMap f z j = 0 := congrFun (coneMap_of_zero e) j
    rw [e', e]
    exact ⟨le_rfl, le_rfl⟩
  · rw [coneMap_apply]
    exact ⟨mul_nonneg h0 (hb _ h j).1, mul_le_of_le_one_right h0 (hb _ h j).2⟩

theorem continuousOn_coneMap {f : (I → ℝ) → J → ℝ} {C : Set (I → ℝ)} (hf : ContinuousOn f C)
    (hb : ∀ x ∈ C, ∀ j, 0 ≤ f x j ∧ f x j ≤ 1) : ContinuousOn (coneMap f) {z | InCone C z} := by
  have hc : Continuous (coordSum I) := continuous_coordSum
  intro z hz
  by_cases h : coordSum I z = 0
  · rw [continuousWithinAt_pi]
    intro j
    have e : coneMap f z j = 0 := congrFun (coneMap_of_zero h) j
    have lim := (hc.tendsto z).mono_left (nhdsWithin_le_nhds (s := {z | InCone C z}))
    rw [h] at lim
    show Filter.Tendsto (fun y => coneMap f y j) (𝓝[{z | InCone C z}] z) (𝓝 (coneMap f z j))
    rw [e]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy using (coneMap_bounds hb hy j).1
    · filter_upwards [self_mem_nhdsWithin] with y hy using (coneMap_bounds hb hy j).2
  · have hU : {y : I → ℝ | coordSum I y ≠ 0} ∈ 𝓝 z :=
      (isOpen_ne_fun hc continuous_const).mem_nhds h
    rw [← continuousWithinAt_inter hU]
    have h1 : ContinuousAt (fun y : I → ℝ => (coordSum I y)⁻¹ • y) z :=
      (hc.continuousAt.inv₀ h).smul continuousAt_id
    have h2 : Set.MapsTo (fun y : I → ℝ => (coordSum I y)⁻¹ • y)
        ({z | InCone C z} ∩ {y : I → ℝ | coordSum I y ≠ 0}) C := by
      rintro y ⟨hy, hy'⟩
      rcases hy.2 with h3 | ⟨-, h3⟩
      · exact absurd (by rw [h3, map_zero]) hy'
      · exact h3
    have h3 : ContinuousWithinAt (fun y : I → ℝ => f ((coordSum I y)⁻¹ • y))
        ({z | InCone C z} ∩ {y : I → ℝ | coordSum I y ≠ 0}) z :=
      ContinuousWithinAt.comp (g := f) (hf _ (h2 ⟨hz, h⟩)) h1.continuousWithinAt h2
    exact hc.continuousWithinAt.smul h3

/-- The linear map `z ↦ |z| a (z / |z|)`. -/
def homog (a : (I → ℝ) →ᵃ[ℝ] (J → ℝ)) : (I → ℝ) →ₗ[ℝ] (J → ℝ) :=
  a.linear + (coordSum I).smulRight (a 0)

theorem homog_apply (a : (I → ℝ) →ᵃ[ℝ] (J → ℝ)) {z : I → ℝ} (h : coordSum I z ≠ 0) :
    homog a z = coordSum I z • a ((coordSum I z)⁻¹ • z) := by
  have e : a ((coordSum I z)⁻¹ • z) = a.linear ((coordSum I z)⁻¹ • z) + a 0 :=
    congrFun a.decomp _
  have e' : homog a z = a.linear z + coordSum I z • a 0 := rfl
  rw [e, e', map_smul a.linear, smul_add, smul_smul, mul_inv_cancel₀ h, one_smul]

end Homogeneous

/-! ### The map between cones over joins -/

section Join

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

/-- The map `(y, z) ↦ (y, |z| f (z / |z|))`, with `(y, 0) ↦ (y, 0)`. -/
def joinMap (f : (I → ℝ) → J → ℝ) (p : V ⊕ I → ℝ) : V ⊕ J → ℝ :=
  Sum.elim (fun w => p (Sum.inl w)) (coneMap f fun i => p (Sum.inr i))

/-- The linear map `(y, z) ↦ (y, T z)`. -/
def joinLin (V : Type*) (T : (I → ℝ) →ₗ[ℝ] (J → ℝ)) : (V ⊕ I → ℝ) →ₗ[ℝ] (V ⊕ J → ℝ) where
  toFun p := Sum.elim (fun w => p (Sum.inl w)) (T fun i => p (Sum.inr i))
  map_add' p q := by
    funext x
    rcases x with w | j
    · rfl
    · exact congrFun (map_add T (fun i => p (Sum.inr i)) fun i => q (Sum.inr i)) j
  map_smul' r p := by
    funext x
    rcases x with w | j
    · rfl
    · exact congrFun (map_smul T r fun i => p (Sum.inr i)) j

theorem joinMap_joinMap {f : (I → ℝ) → J → ℝ} {g : (J → ℝ) → I → ℝ} {C : Set (I → ℝ)}
    {p : V ⊕ I → ℝ} (hp : InCone C fun i => p (Sum.inr i)) (h1 : ∀ x ∈ C, coordSum J (f x) = 1)
    (h2 : ∀ x ∈ C, g (f x) = x) : joinMap g (joinMap f p) = p := by
  funext x
  rcases x with w | i
  · rfl
  · show coneMap g (coneMap f fun i => p (Sum.inr i)) i = p (Sum.inr i)
    rcases hp.2 with hz | ⟨h3, h4⟩
    · have e : coordSum I (fun i => p (Sum.inr i)) = 0 := by rw [hz, map_zero]
      have e' : coneMap f (fun i => p (Sum.inr i)) = 0 := coneMap_of_zero e
      rw [e', coneMap_of_zero (map_zero _)]
      exact (congrFun hz i).symm
    · exact congrFun (coneMap_coneMap h3 (h1 _ h4) (h2 _ h4)) i

theorem isPiecewiseAffineOn_joinMap {f : (I → ℝ) → J → ℝ} {C : Set (I → ℝ)}
    (hf : IsPiecewiseAffineOn f C) (hC : IsCompact C)
    (hb : ∀ x ∈ C, ∀ j, 0 ≤ f x j ∧ f x j ≤ 1) {D : Set (V ⊕ I → ℝ)}
    (hD : ∀ p ∈ D, InCone C fun i => p (Sum.inr i)) : IsPiecewiseAffineOn (joinMap f) D := by
  classical
  have cl : ∀ w, Continuous fun p : V ⊕ I → ℝ => p (Sum.inl w) := fun w => continuous_apply _
  have cr : Continuous fun (p : V ⊕ I → ℝ) (i : I) => p (Sum.inr i) :=
    continuous_pi fun i => continuous_apply _
  constructor
  · refine continuousOn_pi.2 fun x => ?_
    rcases x with w | j
    · exact (cl w).continuousOn
    · exact (continuousOn_pi.1 (continuousOn_coneMap hf.1 hb) j).comp cr.continuousOn
        fun q hq => hD q hq
  · intro p _
    obtain ⟨A, hA⟩ := hf.exists_finset hC
    refine ⟨Set.univ, Filter.univ_mem, insert (joinLin V 0).toAffineMap
      (A.image fun a => (joinLin V (homog a)).toAffineMap), ?_⟩
    rintro q ⟨-, hq⟩
    rcases (hD q hq).2 with hz | ⟨h1, h2⟩
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      have e : coordSum I (fun i => q (Sum.inr i)) = 0 := by rw [hz, map_zero]
      have e' : coneMap f (fun i => q (Sum.inr i)) = 0 := coneMap_of_zero e
      funext x
      rcases x with w | j
      · rfl
      · exact congrFun e' j
    · obtain ⟨a, ha, e⟩ := hA _ h2
      refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha), ?_⟩
      have e' : coneMap f (fun i => q (Sum.inr i)) = homog a fun i => q (Sum.inr i) := by
        rw [homog_apply a h1, ← e]
        exact funext fun _ => rfl
      funext x
      rcases x with w | j
      · rfl
      · exact congrFun e' j

theorem stdSimplex_bounds {y : J → ℝ} (h : y ∈ stdSimplex ℝ J) (j : J) : 0 ≤ y j ∧ y j ≤ 1 :=
  ⟨h.1 j, (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ j)).trans_eq h.2⟩

/-- A piecewise linear homeomorphism between two compact sets of barycentric coordinates extends to
one between the cones over joins. -/
theorem isPLHomeo_joinMap {f : (I → ℝ) → J → ℝ} {g : (J → ℝ) → I → ℝ} {C : Set (I → ℝ)}
    {C' : Set (J → ℝ)} (h : IsPLHomeo f g C C') (hC : IsCompact C) (hC' : IsCompact C')
    (hs : C ⊆ stdSimplex ℝ I) (hs' : C' ⊆ stdSimplex ℝ J) {D : Set (V ⊕ I → ℝ)}
    {D' : Set (V ⊕ J → ℝ)} (hD : ∀ p ∈ D, InCone C fun i => p (Sum.inr i))
    (hD' : ∀ p ∈ D', InCone C' fun i => p (Sum.inr i)) (h1 : Set.MapsTo (joinMap f) D D')
    (h2 : Set.MapsTo (joinMap g) D' D) : IsPLHomeo (joinMap f) (joinMap g) D D' where
  mapsTo := h1
  mapsTo_inv := h2
  left_inv p hp := joinMap_joinMap (hD p hp) (fun _ hx => (hs' (h.mapsTo hx)).2) h.left_inv
  right_inv p hp := joinMap_joinMap (hD' p hp) (fun _ hx => (hs (h.mapsTo_inv hx)).2) h.right_inv
  affine := isPiecewiseAffineOn_joinMap h.affine hC
    (fun _ hx => stdSimplex_bounds (hs' (h.mapsTo hx))) hD
  affine_inv := isPiecewiseAffineOn_joinMap h.affine_inv hC'
    (fun _ hx => stdSimplex_bounds (hs (h.mapsTo_inv hx))) hD'

end Join

/-! ### Points of the cones -/

theorem Cx.smul_mem_space {I : Type*} [Fintype I] (K : Cx I) {z : I → ℝ} (h0 : ∀ i, 0 ≤ z i)
    (h : coordSum I z ≠ 0) {t : Finset I} (ht : t ∈ K.faces) (hz : ∀ i, z i ≠ 0 → i ∈ t) :
    (coordSum I z)⁻¹ • z ∈ K.space := by
  have e : coordSum I ((coordSum I z)⁻¹ • z) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]
  refine ⟨fun i => ?_, e, t, ht, fun i hi => hz i (ne_zero_of_smul hi)⟩
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (coordSum_nonneg h0)) (h0 i)

theorem Cx.space_subset_stdSimplex {I : Type*} [Fintype I] (K : Cx I) :
    K.space ⊆ stdSimplex ℝ I := fun _ hx => ⟨hx.1, hx.2.1⟩

end SmoothCAT
