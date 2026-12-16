import GroupApproximation.RayGraphs.Regions

/-!
# Maps with trivial effect on words are properly homotopic to the identity

Let `f` be a proper map of `Γ_{n,r}` to itself that carries every path from `x` to `y` with word `w`
to a path with word `(κ x)⁻¹ * w * κ y`. On the rays without circles assume also that `f` maps far
points to far points and that `κ = 1` far out. Then `f` is properly homotopic to the identity
(`properlyHomotopic_id`).

The proof moves each vertex `v` to `f v` along a path with word `κ v`. For each edge the four paths
around it bound a square, because the words fit. All these paths and squares are chosen as far out
as possible; this makes the homotopy proper.
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace RayGraphs

/-! ## Squares -/

/-- Four paths around a square, with the right product, bound a square. The sides are traversed at
double speed and then rest. -/
theorem exists_square {X : Type*} [TopologicalSpace X] {p q p' q' : X} (e : Path p q)
    (c : Path p' q') (τ : Path p p') (τ' : Path q q')
    (h : (τ.symm.trans (e.trans τ')).Homotopic c) :
    ∃ F : C(I × I, X), (∀ s, F (0, s) = e s) ∧ (∀ s, F (1, s) = c s) ∧
      (∀ t, F (t, 0) = (τ.trans (Path.refl p')) t) ∧
      ∀ t, F (t, 1) = (τ'.trans (Path.refl q')) t := by
  obtain ⟨P, hP⟩ : ∃ P, P = τ.symm.trans (e.trans τ') := ⟨_, rfl⟩
  rw [← hP] at h
  obtain ⟨H⟩ := h
  have hmem : ∀ z : I × I, (1 - (z.2 : ℝ)) * (1 - (z.1 : ℝ)) / 2 +
      (z.2 : ℝ) * (3 / 4 + (z.1 : ℝ) / 4) ∈ I := by
    intro z
    have h1 := z.1.2.1
    have h2 := z.1.2.2
    have h3 := z.2.2.1
    have h4 := z.2.2.2
    have h5 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h2)
    have h6 := mul_nonneg h3 h1
    have h7 := mul_nonneg (sub_nonneg.2 h4) h1
    have h8 := mul_nonneg h3 (sub_nonneg.2 h2)
    exact mem_Icc.2 ⟨by nlinarith, by nlinarith⟩
  -- The value of `P` on its three parts.
  have hP1 : ∀ (u : I) (t : I), (u : ℝ) = (1 - (t : ℝ)) / 2 → P u = τ t := by
    intro u t hu
    have h1 : (u : ℝ) ≤ 1 / 2 := by linarith [t.2.1]
    rw [hP, Path.trans_apply, dif_pos h1, Path.symm_apply, Function.comp_apply]
    refine congrArg (⇑τ) (Subtype.ext ?_)
    change 1 - 2 * (u : ℝ) = t
    linarith
  have hP2 : ∀ (u : I) (s : I), (u : ℝ) = 1 / 2 + (s : ℝ) / 4 → P u = e s := by
    intro u s hu
    by_cases h1 : (u : ℝ) ≤ 1 / 2
    · have h2 : s = 0 := Subtype.ext (le_antisymm (by rw [Set.Icc.coe_zero]; linarith) s.2.1)
      rw [hP1 u 0 (by rw [hu, h2, Set.Icc.coe_zero]; ring), h2, τ.source, e.source]
    · have h2 : 2 * (u : ℝ) - 1 ≤ 1 / 2 := by linarith [s.2.2]
      rw [hP, Path.trans_apply, dif_neg h1, Path.trans_apply, dif_pos h2]
      refine congrArg (⇑e) (Subtype.ext ?_)
      change 2 * (2 * (u : ℝ) - 1) = s
      linarith
  have hP3 : ∀ (u : I) (t : I), (u : ℝ) = 3 / 4 + (t : ℝ) / 4 → P u = τ' t := by
    intro u t hu
    have h0 := t.2.1
    have h1 : ¬ (u : ℝ) ≤ 1 / 2 := by
      rw [not_le]
      linarith
    by_cases h2 : 2 * (u : ℝ) - 1 ≤ 1 / 2
    · have h3 : t = 0 := Subtype.ext (le_antisymm (by rw [Set.Icc.coe_zero]; linarith) h0)
      rw [hP2 u 1 (by rw [hu, h3, Set.Icc.coe_zero, Set.Icc.coe_one]; ring), h3, τ'.source,
        e.target]
    · rw [hP, Path.trans_apply, dif_neg h1, Path.trans_apply, dif_neg h2]
      refine congrArg (⇑τ') (Subtype.ext ?_)
      change 2 * (2 * (u : ℝ) - 1) - 1 = t
      linarith
  let G : e.toContinuousMap.Homotopy P.toContinuousMap :=
    { toFun := fun z ↦ P ⟨_, hmem z⟩
      continuous_toFun := P.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun s ↦ hP2 _ s (by
        change (1 - (s : ℝ)) * (1 - ((0 : I) : ℝ)) / 2 + (s : ℝ) * (3 / 4 + ((0 : I) : ℝ) / 4) = _
        rw [Set.Icc.coe_zero]
        ring)
      map_one_left := fun s ↦ congrArg (⇑P) (Subtype.ext (by
        change (1 - (s : ℝ)) * (1 - ((1 : I) : ℝ)) / 2 + (s : ℝ) * (3 / 4 + ((1 : I) : ℝ) / 4) = _
        rw [Set.Icc.coe_one]
        ring)) }
  have hG0 : ∀ t, G (t, 0) = τ t := by
    intro t
    change P ⟨_, hmem (t, 0)⟩ = τ t
    refine hP1 _ t ?_
    change (1 - ((0 : I) : ℝ)) * (1 - (t : ℝ)) / 2 + ((0 : I) : ℝ) * (3 / 4 + (t : ℝ) / 4) = _
    rw [Set.Icc.coe_zero]
    ring
  have hG1 : ∀ t, G (t, 1) = τ' t := by
    intro t
    change P ⟨_, hmem (t, 1)⟩ = τ' t
    refine hP3 _ t ?_
    change (1 - ((1 : I) : ℝ)) * (1 - (t : ℝ)) / 2 + ((1 : I) : ℝ) * (3 / 4 + (t : ℝ) / 4) = _
    rw [Set.Icc.coe_one]
    ring
  have hH0 : ∀ t, H.toHomotopy (t, 0) = p' := by
    intro t
    exact (H.eq_fst t (Or.inl rfl)).trans P.source
  have hH1 : ∀ t, H.toHomotopy (t, 1) = q' := by
    intro t
    exact (H.eq_fst t (Or.inr rfl)).trans P.target
  refine ⟨(G.trans H.toHomotopy).toContinuousMap, fun s ↦ (G.trans H.toHomotopy).apply_zero s,
    fun s ↦ (G.trans H.toHomotopy).apply_one s, fun t ↦ ?_, fun t ↦ ?_⟩
  · change (G.trans H.toHomotopy) (t, 0) = _
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht, dif_pos ht]
      exact hG0 _
    · rw [dif_neg ht, dif_neg ht]
      exact hH0 _
  · change (G.trans H.toHomotopy) (t, 1) = _
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht, dif_pos ht]
      exact hG1 _
    · rw [dif_neg ht, dif_neg ht]
      exact hH1 _

/-! ## Paths and squares as far out as possible -/

theorem exists_max {P : ℕ → Prop} (h : ∃ K, P K) (b : ℕ) (hb : ∀ K, P K → K ≤ b) :
    ∃ K₀, P K₀ ∧ ∀ K, P K → K ≤ K₀ := by
  classical
  obtain ⟨K, hK⟩ := h
  exact ⟨Nat.findGreatest P b, Nat.findGreatest_spec (hb K hK) hK,
    fun L hL ↦ Nat.le_findGreatest (hb L hL) hL⟩

variable {n r : ℕ} [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
theorem exists_level_bound (x : RayGraph n r) : ∃ b : ℕ, ∀ j K, x ∈ region j K → K ≤ b := by
  obtain ⟨b, hb⟩ := exists_nat_ge (height x)
  refine ⟨b, fun j K hK ↦ ?_⟩
  have h1 := height_of_region hK
  have h2 : (K : ℝ) ≤ b := by linarith
  exact Nat.cast_le.1 h2

/-- A path with a given word that lies in every region that it can lie in. -/
theorem exists_best_path (x y : RayGraph n r) (w : FreeGroup (Fin n × ℕ)) :
    ∃ p : Path x y, (graphLoops n r).wind p.toContinuousMap = w ∧
      ∀ j K, x ∈ region j K → y ∈ region j K → w ∈ letters (far j K) → ∀ t, p t ∈ region j K := by
  by_cases h : ∃ j K, x ∈ region j K ∧ y ∈ region j K ∧ w ∈ letters (far j K)
  · obtain ⟨j, hj⟩ := h
    obtain ⟨b, hb⟩ := exists_level_bound x
    obtain ⟨K₀, ⟨hx, hy, hw⟩, hmax⟩ := exists_max hj b fun K hK ↦ hb j K hK.1
    obtain ⟨p, hp, hp'⟩ := exists_wind_region hx hy hw
    refine ⟨p, hp, fun j' K hx' hy' hw' t ↦ ?_⟩
    obtain rfl : j = j' := region_disjoint hx hx'
    exact region_mono _ (hmax K ⟨hx', hy', hw'⟩) (hp' t)
  · obtain ⟨p, hp⟩ := (graphLoops n r).exists_wind x y w
    exact ⟨p, hp, fun j K hx hy hw ↦ absurd ⟨j, K, hx, hy, hw⟩ h⟩

/-- The boundary of the unit square. -/
def Rim : Set (I × I) := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

omit [Nonempty (Fin n)] in
/-- A square with a given boundary that lies in every region that contains the boundary. -/
theorem exists_best_square (F : C(I × I, RayGraph n r)) :
    ∃ F' : C(I × I, RayGraph n r), (∀ z ∈ Rim, F' z = F z) ∧
      ∀ j K, (∀ z ∈ Rim, F z ∈ region j K) → ∀ z, F' z ∈ region j K := by
  have h0 : ((0, 0) : I × I) ∈ Rim := Or.inl rfl
  by_cases h : ∃ j K, ∀ z ∈ Rim, F z ∈ region j K
  · obtain ⟨j, hj⟩ := h
    obtain ⟨b, hb⟩ := exists_level_bound (F (0, 0))
    obtain ⟨K₀, hK₀, hmax⟩ := exists_max hj b fun K hK ↦ hb j K (hK _ h0)
    obtain ⟨ρ, hρ, hρ'⟩ := exists_push (n := n) (r := r) j K₀
    refine ⟨ρ.comp F, fun z hz ↦ hρ' _ (hK₀ z hz), fun j' K hK z ↦ ?_⟩
    obtain rfl : j = j' := region_disjoint (hK₀ _ h0) (hK _ h0)
    exact region_mono _ (hmax K hK) (hρ _)
  · exact ⟨F, fun _ _ ↦ rfl, fun j K hK ↦ absurd ⟨j, K, hK⟩ h⟩

/-! ## The images of regions -/

/-- A proper map carries a region far out into one region. -/
theorem exists_region_image {f : C(RayGraph n r, RayGraph n r)} (hf : IsProperMap f)
    (j : Fin n ⊕ Fin r) (K : ℕ) :
    ∃ (j' : Fin n ⊕ Fin r) (N : ℕ), ∀ x ∈ region j N, f x ∈ region j' K := by
  obtain ⟨R', hR'⟩ := (isProperMap_iff f).1 hf ((K : ℝ) + 1 / 2)
  obtain ⟨N, hN⟩ := exists_nat_ge R'
  have h1 : ∀ x ∈ region j N, (K : ℝ) + 1 / 2 ≤ height (f x) := by
    intro x hx
    refine hR' x ?_
    have h2 := height_of_region hx
    linarith
  have h2 : (vert (some (j, N)) : RayGraph n r) ∈ region j N := vert_mem_region j le_rfl
  obtain ⟨j', hj'⟩ := exists_region (h1 _ h2)
  have h3 : f '' region j N ⊆ region j' K := by
    refine subset_region ((isPreconnected_region j N).image _ f.continuous.continuousOn) ?_
      ⟨_, h2, rfl⟩ hj'
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  exact ⟨j', N, fun x hx ↦ h3 ⟨x, hx, rfl⟩⟩

/-- The data of a map on a region that goes to a region. -/
theorem data_mem_far {f : C(RayGraph n r, RayGraph n r)}
    {a : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)} {κ : RayGraph n r → FreeGroup (Fin n × ℕ)}
    (hd : (graphLoops n r).IsData f a κ) {j j' : Fin n ⊕ Fin r} {K N : ℕ}
    (h : ∀ x ∈ region j N, f x ∈ region j' K) {x y : RayGraph n r} (hx : x ∈ region j N)
    (hy : y ∈ region j N) {w : FreeGroup (Fin n × ℕ)} (hw : w ∈ letters (far j N)) :
    (κ x)⁻¹ * a w * κ y ∈ letters (far j' K) := by
  obtain ⟨p, hp, hp'⟩ := exists_wind_region hx hy hw
  have h1 := hd p
  rw [hp] at h1
  rw [← h1]
  exact wind_mem_far (p.map f.continuous) fun t ↦ h _ (hp' t)

/-! ## The homotopy -/

/-- A proper map whose effect on words is trivial is properly homotopic to the identity. On the
rays without circles, `f` has to preserve the end, and `κ` has to be `1` far out. -/
theorem properlyHomotopic_id {f : C(RayGraph n r, RayGraph n r)} (hf : IsProperMap f)
    {κ : RayGraph n r → FreeGroup (Fin n × ℕ)}
    (hd : (graphLoops n r).IsData f (MonoidHom.id _) κ)
    (hend : ∀ (i : Fin r) (K : ℕ), ∃ N : ℕ, ∀ x ∈ region (Sum.inr i) N, f x ∈ region (Sum.inr i) K)
    (hone : ∀ i : Fin r, ∃ N : ℕ, ∀ x ∈ region (Sum.inr i) N, κ x = 1) :
    ProperlyHomotopic (ContinuousMap.id (RayGraph n r)) f := by
  -- Far out on a ray, `f` stays far out on this ray, and `κ` has only letters far out.
  have hfar : ∀ (j : Fin n ⊕ Fin r) (K : ℕ), ∃ N : ℕ, ∀ x ∈ region j N,
      f x ∈ region j K ∧ κ x ∈ letters (far j K) := by
    rintro (i | i) K
    · obtain ⟨j', N, hN⟩ := exists_region_image hf (Sum.inl i) K
      refine ⟨N, fun x hx ↦ ?_⟩
      have h1 : FreeGroup.of (i, N) ∈ letters (far (Sum.inl i : Fin n ⊕ Fin r) N) :=
        of_mem_letters ⟨rfl, le_rfl⟩
      have h0 := data_mem_far hd hN hx hx h1
      rw [MonoidHom.id_apply] at h0
      obtain ⟨h2, h3⟩ := mem_letters_of_conj h0
      have h4 : (Sum.inl i : Fin n ⊕ Fin r) = j' := h2.1
      rw [h4]
      exact ⟨hN x hx, h3⟩
    · obtain ⟨N, hN⟩ := hend i K
      obtain ⟨M, hM⟩ := hone i
      refine ⟨max N M, fun x hx ↦ ⟨hN x (region_mono _ (le_max_left _ _) hx), ?_⟩⟩
      rw [hM x (region_mono _ (le_max_right _ _) hx)]
      exact one_mem _
  -- The paths of the vertices.
  choose τ hτ hτ' using fun v : Vertex n r ↦ exists_best_path (vert v) (f (vert v)) (κ (vert v))
  -- The squares of the edges.
  have hsq : ∀ e : Edge n r, ∃ F : C(I × I, RayGraph n r), (∀ s, F (0, s) = edge e s) ∧
      (∀ s, F (1, s) = f (edge e s)) ∧
      (∀ t, F (t, 0) = ((τ (src e)).trans (Path.refl _)) t) ∧
      ∀ t, F (t, 1) = ((τ (tgt e)).trans (Path.refl _)) t := by
    intro e
    refine exists_square (edge e) ((edge e).map f.continuous) (τ (src e)) (τ (tgt e)) ?_
    refine (graphLoops n r).homotopic_of_wind ?_
    have h1 : (graphLoops n r).wind ((edge e).map f.continuous).toContinuousMap = _ := hd (edge e)
    rw [h1, (graphLoops n r).wind_trans, (graphLoops n r).wind_trans, (graphLoops n r).wind_symm,
      hτ, hτ, MonoidHom.id_apply, mul_assoc]
  choose F hF0 hF1 hFs hFt using hsq
  choose F' hF' hF'' using fun e ↦ exists_best_square (F e)
  -- Glue the squares.
  let zv : Vertex n r → C(I, RayGraph n r) := fun v ↦
    ((τ v).trans (Path.refl _)).toContinuousMap
  let ze : ∀ e, Path (zv (src e)) (zv (tgt e)) := fun e ↦
    { toContinuousMap := ((F' e).comp ⟨Prod.swap, continuous_swap⟩).curry
      source' := by
        ext1 t
        change F' e (t, 0) = ((τ (src e)).trans (Path.refl _)) t
        rw [hF' e (t, 0) (Or.inr (Or.inr (Or.inl rfl))), hFs]
      target' := by
        ext1 t
        change F' e (t, 1) = ((τ (tgt e)).trans (Path.refl _)) t
        rw [hF' e (t, 1) (Or.inr (Or.inr (Or.inr rfl))), hFt] }
  obtain ⟨G, hG⟩ := exists_glue zv ze
  have hG' : ∀ e s t, G (edge e s) t = F' e (t, s) := by
    intro e s t
    rw [hG]
    rfl
  let H : (ContinuousMap.id (RayGraph n r)).Homotopy f :=
    { toContinuousMap := G.uncurry.comp ⟨Prod.swap, continuous_swap⟩
      map_zero_left := by
        intro x
        obtain ⟨e, s, rfl⟩ := exists_edge x
        change G (edge e s) 0 = edge e s
        rw [hG', hF' e (0, s) (Or.inl rfl), hF0]
      map_one_left := by
        intro x
        obtain ⟨e, s, rfl⟩ := exists_edge x
        change G (edge e s) 1 = f (edge e s)
        rw [hG', hF' e (1, s) (Or.inr (Or.inl rfl)), hF1] }
  have hH : ∀ t e s, H (t, edge e s) = F' e (t, s) := fun t e s ↦ hG' e s t
  refine ⟨H, (isProperMap_iff_homotopy H).2 fun R ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge R
  choose N hN using fun j ↦ hfar j K
  obtain ⟨M, hM, hKM⟩ : ∃ M : ℕ, (∀ j, N j ≤ M) ∧ K ≤ M :=
    ⟨Finset.univ.sup N + K, fun j ↦
      (Finset.le_sup (f := N) (Finset.mem_univ j)).trans (Nat.le_add_right _ _),
      Nat.le_add_left _ _⟩
  refine ⟨(M : ℝ) + 3, ?_⟩
  rintro ⟨t, x⟩ hx
  obtain ⟨e, s, rfl⟩ := exists_edge x
  have h1 : (M : ℝ) + 3 ≤ height (edge e s) := hx
  have h2 := height_le_lev e s
  have h3 : (M : ℝ) < lev e := by linarith
  have h4 : M < lev e := Nat.cast_lt.1 h3
  have h5 : ∀ s, edge e s ∈ region (arm e) M := edge_mem_region e M h4
  have h6 : ∀ x ∈ region (arm e) M, f x ∈ region (arm e) K ∧ κ x ∈ letters (far (arm e) K) :=
    fun x hx ↦ hN (arm e) x (region_mono _ (hM _) hx)
  have h7 : ∀ v, vert v ∈ region (arm e) M →
      ∀ t, ((τ v).trans (Path.refl _)) t ∈ region (arm e) K := by
    intro v hv
    have h8 := h6 _ hv
    exact trans_mem (hτ' v _ _ (region_mono _ hKM hv) h8.1 h8.2) fun _ ↦ h8.1
  have hsrc : vert (src e) ∈ region (arm e) M := by
    have h8 := h5 0
    rwa [(edge e).source] at h8
  have htgt : vert (tgt e) ∈ region (arm e) M := by
    have h8 := h5 1
    rwa [(edge e).target] at h8
  have h9 : F' e (t, s) ∈ region (arm e) K := by
    refine hF'' e _ _ ?_ _
    rintro ⟨t', s'⟩ (h | h | h | h)
    · have h' : t' = 0 := h
      rw [h', hF0]
      exact region_mono _ hKM (h5 s')
    · have h' : t' = 1 := h
      rw [h', hF1]
      exact (h6 _ (h5 s')).1
    · have h' : s' = 0 := h
      rw [h', hFs]
      exact h7 _ hsrc t'
    · have h' : s' = 1 := h
      rw [h', hFt]
      exact h7 _ htgt t'
  rw [hH]
  have h10 := height_of_region h9
  linarith

end RayGraphs

end
