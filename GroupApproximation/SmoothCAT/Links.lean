import GroupApproximation.SmoothCAT.Parts
import GroupApproximation.SmoothCAT.PiecewiseAffine

/-!
# Part 7a: the links after the special subdivision

Let the complexes `X v` thicken `K`, and let `S` be a special subdivision of their union. Then the
links `vertexLink K (subdivide X S c) v` have the properties `IsGoodLink`, and the cones over them
are still piecewise linearly homeomorphic to `ℝ⁴`.

* The combinatorial properties are Lemmas B and C of the written proof, without the metric.
* The homeomorphism `f` from `|S|` to the union of the `|X v|` respects all simplices of the union.
  Its extension `hom f` to the cones, with `hom f (r • x) = r • f x` for `x` in `|S|` and `r ≥ 0`,
  is piecewise linear. Together with the identity on the coordinates in `V` it maps the cone over
  the new link to the cone over the old one.
-/

open scoped Topology

namespace SmoothCAT

namespace Links

/-! ### Combinatorics -/

section Combinatorics

variable {V I W : Type} [Fintype V] [Fintype I] [Fintype W] [DecidableEq V] [DecidableEq I]
  [DecidableEq W] {K : Cx V} {X : V → Cx I} {S : Cx W} {c : W → Finset I} {v : V}

omit [Fintype V] in
theorem disjSum_mem {J : Type} {Y : V → Cx J} {s : Finset V} {t : Finset J} :
    s.disjSum t ∈ (vertexLink K Y v).faces ↔ (s.disjSum t).Nonempty ∧ v ∉ s ∧
      insert v s ∈ K.faces ∧ (t.Nonempty → ∀ w ∈ insert v s, t ∈ (Y w).faces) := by
  show ((s.disjSum t).Nonempty ∧ v ∉ (s.disjSum t).toLeft ∧
    insert v (s.disjSum t).toLeft ∈ K.faces ∧ ((s.disjSum t).toRight.Nonempty →
      ∀ w ∈ insert v (s.disjSum t).toLeft, (s.disjSum t).toRight ∈ (Y w).faces)) ↔ _
  rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]

omit [Fintype V] [Fintype W] in
theorem pair_left_right (w : V) (u : W) :
    ({Sum.inl w, Sum.inr u} : Finset (V ⊕ W)) = ({w} : Finset V).disjSum {u} := by
  ext x
  rcases x with x | x <;> simp

omit [Fintype V] [Fintype W] in
theorem pair_right_right (u u' : W) :
    ({Sum.inr u, Sum.inr u'} : Finset (V ⊕ W)) = (∅ : Finset V).disjSum {u, u'} := by
  ext x
  rcases x with x | x <;> simp

omit [Fintype V] [Fintype W] in
theorem pair_left_left (w w' : V) :
    ({Sum.inl w, Sum.inl w'} : Finset (V ⊕ W)) = ({w, w'} : Finset V).disjSum ∅ := by
  ext x
  rcases x with x | x <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The carrier of a vertex is not empty. -/
theorem carrier_nonempty (hS : IsSpecialSubdivision (unionCx X) S c) (u : W) : (c u).Nonempty :=
  ((unionCx X).isRelLowerSet_faces (hS.carrier u)).1

/-- The neighbours in `V` of a vertex `u` of the subdivision. -/
theorem mem_nbrs (hX : IsThickening K X) (hS : IsSpecialSubdivision (unionCx X) S c) {w : V}
    {u : W} : w ∈ nbrs (vertexLink K (subdivide X S c) v) u ↔
      w ≠ v ∧ c u ∈ (X v).faces ∧ c u ∈ (X w).faces := by
  show ({Sum.inl w, Sum.inr u} : Finset (V ⊕ W)) ∈
    (vertexLink K (subdivide X S c) v).faces ↔ _
  rw [pair_left_right, disjSum_mem]
  constructor
  · rintro ⟨-, h1, -, h3⟩
    have k := h3 (Finset.singleton_nonempty u)
    exact ⟨fun e => h1 (Finset.mem_singleton.2 e.symm),
      (k v (Finset.mem_insert_self _ _)).2 u (Finset.mem_singleton_self u),
      (k w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2 u
        (Finset.mem_singleton_self u)⟩
  · rintro ⟨h1, h2, h3⟩
    have k : ∀ x ∈ insert v ({w} : Finset V), c u ∈ (X x).faces := by
      intro x hx
      rcases Finset.mem_insert.1 hx with e | hx
      · rw [e]
        exact h2
      · rw [Finset.mem_singleton.1 hx]
        exact h3
    refine ⟨⟨Sum.inr u, Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self u)⟩,
      fun e => h1 (Finset.mem_singleton.1 e).symm,
      hX.meet _ _ (Finset.insert_nonempty _ _) (carrier_nonempty hS u) k,
      fun _ x hx => ⟨hS.vertex u, fun b hb => ?_⟩⟩
    rw [Finset.mem_singleton.1 hb]
    exact k x hx

omit [Fintype V] [Fintype I] [Fintype W] [DecidableEq I] in
/-- Two vertices of the subdivision that are adjacent in the link. -/
theorem pair_mem (hv : {v} ∈ K.faces) {u u' : W} :
    ({Sum.inr u, Sum.inr u'} : Finset (V ⊕ W)) ∈ (vertexLink K (subdivide X S c) v).faces ↔
      {u, u'} ∈ S.faces ∧ c u ∈ (X v).faces ∧ c u' ∈ (X v).faces := by
  rw [pair_right_right, disjSum_mem]
  constructor
  · rintro ⟨-, -, -, h⟩
    have k := h (Finset.insert_nonempty _ _) v (Finset.mem_insert_self _ _)
    exact ⟨k.1, k.2 u (Finset.mem_insert_self _ _),
      k.2 u' (Finset.mem_insert_of_mem (Finset.mem_singleton_self u'))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨Sum.inr u, Finset.inr_mem_disjSum.2 (Finset.mem_insert_self _ _)⟩,
      Finset.notMem_empty v, hv, fun _ x hx => ⟨h1, fun b hb => ?_⟩⟩
    have e : x = v := Finset.mem_singleton.1 hx
    rw [e]
    rcases Finset.mem_insert.1 hb with e' | hb
    · rw [e']
      exact h2
    · rw [Finset.mem_singleton.1 hb]
      exact h3

/-- The mixed case of `no_square`: Lemma B of the written proof. -/
theorem mixed_square (hv : {v} ∈ K.faces) (hX : IsThickening K X)
    (hS : IsSpecialSubdivision (unionCx X) S c) {u u' b : W} {w : V}
    (h : ({Sum.inr u, Sum.inr u'} : Finset (V ⊕ W)) ∉
      (vertexLink K (subdivide X S c) v).faces)
    (h1 : w ∈ nbrs (vertexLink K (subdivide X S c) v) u)
    (h2 : w ∈ nbrs (vertexLink K (subdivide X S c) v) u')
    (h3 : ({Sum.inr b, Sum.inr u} : Finset (V ⊕ W)) ∈ (vertexLink K (subdivide X S c) v).faces)
    (h4 : ({Sum.inr b, Sum.inr u'} : Finset (V ⊕ W)) ∈ (vertexLink K (subdivide X S c) v).faces) :
    w ∈ nbrs (vertexLink K (subdivide X S c) v) b := by
  obtain ⟨hw, a1, a2⟩ := (mem_nbrs hX hS).1 h1
  obtain ⟨-, b1, b2⟩ := (mem_nbrs hX hS).1 h2
  obtain ⟨c1, c2, -⟩ := (pair_mem hv).1 h3
  obtain ⟨d1, -, -⟩ := (pair_mem hv).1 h4
  by_contra hb
  have hbw : c b ∉ (X w).faces := fun e => hb ((mem_nbrs hX hS).2 ⟨hw, c2, e⟩)
  have sub : ∀ x : W, {b, x} ∈ S.faces → c x ∈ (X w).faces → c x ⊆ c b := by
    intro x hx hxw
    rcases hS.chain b x hx with e | e
    · exact absurd (((X w).isRelLowerSet_faces hxw).2 e (carrier_nonempty hS b)) hbw
    · exact e
  have s1 := sub u c1 a2
  have s2 := sub u' d1 b2
  have hne : (c u ∪ c u').Nonempty := (carrier_nonempty hS u).mono Finset.subset_union_left
  have huv : c u ∪ c u' ∈ (X v).faces :=
    ((X v).isRelLowerSet_faces c2).2 (Finset.union_subset s1 s2) hne
  have huw : c u ∪ c u' ∈ (X w).faces := by
    refine hX.full v w _ huv fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact ((X w).isRelLowerSet_faces a2).2 (Finset.singleton_subset_iff.2 hi)
        (Finset.singleton_nonempty i)
    · exact ((X w).isRelLowerSet_faces b2).2 (Finset.singleton_subset_iff.2 hi)
        (Finset.singleton_nonempty i)
  have hlt : c u ∪ c u' ⊂ c b := lt_of_le_of_ne (Finset.union_subset s1 s2) fun e => by
    rw [e] at huw
    exact hbw huw
  rw [Finset.pair_comm] at c1 d1
  exact h ((pair_mem hv).2 ⟨hS.boundary u u' b c1 d1 hlt, a1, b1⟩)

/-- A set of common neighbours of `u` spans a simplex. -/
theorem simplex_of_nbrs (hX : IsThickening K X) (hS : IsSpecialSubdivision (unionCx X) S c)
    {u : W} {s : Finset V} (hs : s.Nonempty)
    (h : ∀ w ∈ s, w ∈ nbrs (vertexLink K (subdivide X S c) v) u) :
    s.disjSum ∅ ∈ (vertexLink K (subdivide X S c) v).faces := by
  obtain ⟨w₀, hw₀⟩ := hs
  refine disjSum_mem.2 ⟨⟨Sum.inl w₀, Finset.inl_mem_disjSum.2 hw₀⟩,
    fun e => ((mem_nbrs hX hS).1 (h v e)).1 rfl,
    hX.meet _ (c u) (Finset.insert_nonempty _ _) (carrier_nonempty hS u) fun w hw => ?_,
    fun e => absurd e Finset.not_nonempty_empty⟩
  rcases Finset.mem_insert.1 hw with e | hw
  · rw [e]
    exact ((mem_nbrs hX hS).1 (h w₀ hw₀)).2.1
  · exact ((mem_nbrs hX hS).1 (h w hw)).2.2

theorem isGoodLink (h3 : ∀ s ∈ K.faces, s.card ≤ 3) (hv : {v} ∈ K.faces) (hX : IsThickening K X)
    (hS : IsSpecialSubdivision (unionCx X) S c) :
    IsGoodLink (vertexLink K (subdivide X S c) v) where
  graph s hs := by
    have k := h3 _ hs.2.2.1
    rw [Finset.card_insert_of_notMem hs.2.1] at k
    omega
  simplex u s hs h := simplex_of_nbrs hX hS hs h
  chain u u' h := by
    obtain ⟨h1, h2, h3⟩ := (pair_mem hv).1 h
    have key : ∀ x y : W, c x ⊆ c y → nbrs (vertexLink K (subdivide X S c) v) y ⊆
        nbrs (vertexLink K (subdivide X S c) v) x := by
      intro x y hxy w hw
      obtain ⟨k1, k2, k3⟩ := (mem_nbrs hX hS).1 hw
      exact (mem_nbrs hX hS).2 ⟨k1, ((X v).isRelLowerSet_faces k2).2 hxy (carrier_nonempty hS x),
        ((X w).isRelLowerSet_faces k3).2 hxy (carrier_nonempty hS x)⟩
    rcases hS.chain u u' h1 with e | e
    · exact Or.inr (key u u' e)
    · exact Or.inl (key u' u e)
  join s t hne hs ht hst := by
    refine disjSum_mem.2 ⟨hne, fun hvs => (disjSum_mem.1 (hs ⟨v, hvs⟩)).2.1 hvs, ?_, fun htn w hw =>
      ⟨hS.flag t htn fun a ha b hb => ((pair_mem hv).1 (ht a ha b hb)).1, fun b hb => ?_⟩⟩
    · rcases s.eq_empty_or_nonempty with e | hsn
      · rw [e]
        exact hv
      · exact (disjSum_mem.1 (hs hsn)).2.2.1
    · rcases Finset.mem_insert.1 hw with e | hw
      · rw [e]
        exact ((pair_mem hv).1 (ht b hb b hb)).2.1
      · exact ((mem_nbrs hX hS).1 (hst b hb w hw)).2.2
  no_square u u' h a b h1 h2 h3 h4 := by
    rcases a with w | a <;> rcases b with w' | b
    · rw [pair_left_left]
      refine simplex_of_nbrs hX hS (u := u) (Finset.insert_nonempty _ _) fun x hx => ?_
      rcases Finset.mem_insert.1 hx with e | hx
      · rw [e]
        exact h1
      · rw [Finset.mem_singleton.1 hx]
        exact h3
    · exact mixed_square hv hX hS h h1 h2 h3 h4
    · rw [Finset.pair_comm]
      exact mixed_square hv hX hS h h3 h4 h1 h2
    · have a1 := (pair_mem hv).1 h1
      have a2 := (pair_mem hv).1 h2
      have a3 := (pair_mem hv).1 h3
      have a4 := (pair_mem hv).1 h4
      rcases hS.no_square a u b u' a1.1 (by rw [Finset.pair_comm]; exact a3.1) a4.1
        (by rw [Finset.pair_comm]; exact a2.1) with e | e
      · exact (pair_mem hv).2 ⟨e, a1.2.1, a3.2.1⟩
      · exact absurd ((pair_mem hv).2 ⟨e, a1.2.2, a2.2.2⟩) h

end Combinatorics

/-! ### The extension of a map to the cones -/

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

/-- The homogeneous extension of a map from the simplex `∑ x a = 1` to the cone over it. -/
def hom (f : (A → ℝ) → B → ℝ) (z : A → ℝ) : B → ℝ := (∑ a, z a) • f ((∑ a, z a)⁻¹ • z)

omit [Fintype B] in
theorem hom_zero (f : (A → ℝ) → B → ℝ) : hom f 0 = 0 := by
  have e : ∑ a : A, (0 : A → ℝ) a = 0 := Finset.sum_const_zero
  rw [hom, e, zero_smul]

theorem unit_mem {S : Cx A} {z : A → ℝ} (hz : z ∈ S.cone) (h0 : z ≠ 0) :
    0 < ∑ a, z a ∧ (∑ a, z a)⁻¹ • z ∈ S.space := by
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 h0
  have hp : 0 < ∑ a, z a := Finset.sum_pos' (fun a _ => hz.1 a)
    ⟨a₀, Finset.mem_univ a₀, lt_of_le_of_ne (hz.1 a₀) (Ne.symm ha₀)⟩
  refine ⟨hp, fun a => mul_nonneg (inv_nonneg.2 hp.le) (hz.1 a), ?_, ?_⟩
  · show ∑ a, (∑ a, z a)⁻¹ * z a = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ hp.ne']
  · rcases hz.2 with h | ⟨s, hs, h⟩
    · exact absurd h h0
    · refine ⟨s, hs, fun a ha => h a fun e => ha ?_⟩
      show (∑ a, z a)⁻¹ * z a = 0
      rw [e, mul_zero]

/-- The extensions of inverse maps are inverse maps between the cones. -/
theorem hom_spec {S : Cx A} {T : Cx B} {f : (A → ℝ) → B → ℝ} {g : (B → ℝ) → A → ℝ}
    (h : IsPLHomeo f g S.space T.space) {z : A → ℝ} (hz : z ∈ S.cone) :
    hom f z ∈ T.cone ∧ hom g (hom f z) = z := by
  by_cases h0 : z = 0
  · rw [h0, hom_zero, hom_zero]
    exact ⟨⟨fun _ => le_rfl, Or.inl rfl⟩, rfl⟩
  obtain ⟨hp, hu⟩ := unit_mem hz h0
  have hy := h.mapsTo hu
  have hs : ∑ b, hom f z b = ∑ a, z a := by
    show ∑ b, (∑ a, z a) * f ((∑ a, z a)⁻¹ • z) b = _
    rw [← Finset.mul_sum, hy.2.1, mul_one]
  refine ⟨⟨fun b => mul_nonneg hp.le (hy.1 b), Or.inr ?_⟩, ?_⟩
  · obtain ⟨t, ht, k⟩ := hy.2.2
    refine ⟨t, ht, fun b hb => k b fun e => hb ?_⟩
    show (∑ a, z a) * f ((∑ a, z a)⁻¹ • z) b = 0
    rw [e, mul_zero]
  · have e : hom g (hom f z) = (∑ b, hom f z b) • g ((∑ b, hom f z b)⁻¹ • hom f z) := rfl
    rw [e, hs, hom, inv_smul_smul₀ hp.ne', h.left_inv _ hu, smul_inv_smul₀ hp.ne']

omit [Fintype B] in
theorem isCompact_space (S : Cx A) : IsCompact S.space := by
  have e : S.space = ⋃ s ∈ S.faces, {x : A → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 ∧
      ∀ a, a ∉ s → x a = 0} := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨h0, h1, s, hs, h⟩
      refine ⟨s, hs, h0, h1, fun a ha => ?_⟩
      by_contra h'
      exact ha (h a h')
    · rintro ⟨s, hs, h0, h1, h⟩
      refine ⟨h0, h1, s, hs, fun a ha => ?_⟩
      by_contra h'
      exact ha (h a h')
  have hc : IsClosed S.space := by
    rw [e]
    refine (Set.toFinite _).isClosed_biUnion fun s _ => ?_
    have h1 : IsClosed {x : A → ℝ | ∀ a, 0 ≤ x a} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {x : A → ℝ | ∑ a, x a = 1} :=
      isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
    have h3 : IsClosed {x : A → ℝ | ∀ a, a ∉ s → x a = 0} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply a) continuous_const
    exact h1.inter (h2.inter h3)
  refine (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  rintro x ⟨h0, h1, -⟩
  refine ⟨fun a => h0 a, fun a => ?_⟩
  have k := Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ a)
  rw [h1] at k
  exact k

/-- The sum of the coordinates. -/
def sumL (A : Type) [Fintype A] : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ a, z a
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r z := (Finset.mul_sum Finset.univ z r).symm

/-- The homogeneous extension of an affine map is linear. -/
def homAffine (a : (A → ℝ) →ᵃ[ℝ] (B → ℝ)) : (A → ℝ) →ᵃ[ℝ] (B → ℝ) :=
  (a.linear + (sumL A).smulRight (a 0)).toAffineMap

theorem piecewiseAffine_hom {S : Cx A} {f : (A → ℝ) → B → ℝ}
    (h : IsPiecewiseAffineOn f S.space) : IsPiecewiseAffineOn (hom f) S.cone := by
  classical
  have hσ : Continuous fun z : A → ℝ => ∑ a, z a :=
    continuous_finsetSum _ fun a _ => continuous_apply a
  refine ⟨fun z hz => ?_, fun z _ => ?_⟩
  · by_cases h0 : z = 0
    · obtain ⟨C, hC⟩ := (isCompact_space S).exists_bound_of_continuousOn h.1
      have k : Filter.Tendsto (fun y : A → ℝ => (∑ a, y a) * C) (𝓝[S.cone] z) (𝓝 0) := by
        have k' : Filter.Tendsto (fun y : A → ℝ => (∑ a, y a) * C) (𝓝 z)
            (𝓝 ((∑ a, z a) * C)) := (hσ.mul continuous_const).tendsto z
        have e : (∑ a, z a) * C = 0 := by
          rw [h0]
          show (∑ _a : A, (0 : ℝ)) * C = 0
          rw [Finset.sum_const_zero, zero_mul]
        rw [e] at k'
        exact k'.mono_left nhdsWithin_le_nhds
      show Filter.Tendsto (hom f) (𝓝[S.cone] z) (𝓝 (hom f z))
      rw [h0, hom_zero, ← h0]
      refine squeeze_zero_norm' ?_ k
      filter_upwards [self_mem_nhdsWithin] with y hy
      by_cases hy0 : y = 0
      · rw [hy0, hom_zero, norm_zero]
        show 0 ≤ (∑ _a : A, (0 : ℝ)) * C
        rw [Finset.sum_const_zero, zero_mul]
      · obtain ⟨hp, hu⟩ := unit_mem hy hy0
        rw [hom, norm_smul, Real.norm_of_nonneg hp.le]
        exact mul_le_mul_of_nonneg_left (hC _ hu) hp.le
    · have hU : {y : A → ℝ | ∑ a, y a ≠ 0} ∈ 𝓝 z :=
        (isOpen_ne_fun hσ continuous_const).mem_nhds (unit_mem hz h0).1.ne'
      rw [← continuousWithinAt_inter hU]
      have k : ContinuousOn (hom f) (S.cone ∩ {y : A → ℝ | ∑ a, y a ≠ 0}) := by
        refine hσ.continuousOn.smul (h.1.comp
          ((hσ.continuousOn.inv₀ fun y hy => hy.2).smul continuousOn_id) fun y hy => ?_)
        refine (unit_mem hy.1 fun e => hy.2 ?_).2
        rw [e]
        exact Finset.sum_const_zero
      exact k z ⟨hz, (unit_mem hz h0).1.ne'⟩
  · obtain ⟨D, hD⟩ := h.exists_finset (isCompact_space S)
    refine ⟨Set.univ, Filter.univ_mem, insert 0 (D.image homAffine), fun y hy => ?_⟩
    by_cases hy0 : y = 0
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      rw [hy0, hom_zero]
      rfl
    · obtain ⟨hp, hu⟩ := unit_mem hy.2 hy0
      obtain ⟨a, ha, e⟩ := hD _ hu
      refine ⟨homAffine a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha), ?_⟩
      have d : a ((∑ b, y b)⁻¹ • y) = a.linear ((∑ b, y b)⁻¹ • y) + a 0 :=
        congrFun a.decomp ((∑ b, y b)⁻¹ • y)
      show (∑ b, y b) • f ((∑ b, y b)⁻¹ • y) = a.linear y + (∑ b, y b) • a 0
      rw [e, d, smul_add, map_smul, smul_inv_smul₀ hp.ne']

/-! ### The identity on the coordinates in `V` -/

variable {V : Type} [Fintype V]

/-- The map that is `p` on the coordinates in `A` and the identity on those in `V`. -/
def extend (V : Type) (p : (A → ℝ) → B → ℝ) (x : V ⊕ A → ℝ) : V ⊕ B → ℝ :=
  Sum.elim (fun w => x (Sum.inl w)) (p fun a => x (Sum.inr a))

/-- The inclusion of the coordinates in `V`. -/
def inL (V B : Type) : (V → ℝ) →ₗ[ℝ] (V ⊕ B → ℝ) where
  toFun y := Sum.elim y 0
  map_add' _ _ := funext fun k => by rcases k with w | b <;> simp
  map_smul' _ _ := funext fun k => by rcases k with w | b <;> simp

/-- The inclusion of the coordinates in `B`. -/
def inR (V B : Type) : (B → ℝ) →ₗ[ℝ] (V ⊕ B → ℝ) where
  toFun z := Sum.elim 0 z
  map_add' _ _ := funext fun k => by rcases k with w | b <;> simp
  map_smul' _ _ := funext fun k => by rcases k with w | b <;> simp

theorem piecewiseAffine_extend {p : (A → ℝ) → B → ℝ} {C : Set (V ⊕ A → ℝ)} {C' : Set (A → ℝ)}
    (h : IsPiecewiseAffineOn p C') (hC : ∀ x ∈ C, (fun a => x (Sum.inr a)) ∈ C') :
    IsPiecewiseAffineOn (extend V p) C := by
  have h1 := IsPiecewiseAffineOn.of_linearMap
    ((inL V B).comp (LinearMap.funLeft ℝ ℝ (Sum.inl : V → V ⊕ A))) C
  have h2 := (IsPiecewiseAffineOn.of_linearMap (inR V B) Set.univ).comp
    (h.comp (IsPiecewiseAffineOn.of_linearMap
      (LinearMap.funLeft ℝ ℝ (Sum.inr : A → V ⊕ A)) C) hC) fun _ _ => Set.mem_univ _
  refine (h1.add h2).congr fun x _ => funext fun k => ?_
  rcases k with w | b
  · show x (Sum.inl w) = x (Sum.inl w) + 0
    rw [add_zero]
  · show p (fun a => x (Sum.inr a)) b = 0 + p (fun a => x (Sum.inr a)) b
    rw [zero_add]

/-! ### The homeomorphism between the cones over the links -/

omit [Fintype A] [Fintype V] in
/-- The points of the cone over `vertexLink K X v`. -/
theorem mem_cone_iff [DecidableEq V] {K : Cx V} {X : V → Cx A} {v : V} (hv : {v} ∈ K.faces)
    {x : V ⊕ A → ℝ} : x ∈ (vertexLink K X v).cone ↔ (∀ k, 0 ≤ x k) ∧ ∃ s : Finset V, v ∉ s ∧
      insert v s ∈ K.faces ∧ (∀ w, x (Sum.inl w) ≠ 0 → w ∈ s) ∧ ((∃ a, x (Sum.inr a) ≠ 0) →
        ∃ r, (∀ w ∈ insert v s, r ∈ (X w).faces) ∧ ∀ a, x (Sum.inr a) ≠ 0 → a ∈ r) := by
  constructor
  · rintro ⟨h0, h | ⟨u, hu, h⟩⟩
    · refine ⟨h0, ∅, Finset.notMem_empty v, hv, fun w hw => absurd (congrFun h _) hw, ?_⟩
      rintro ⟨a, ha⟩
      exact absurd (congrFun h _) ha
    · refine ⟨h0, u.toLeft, hu.2.1, hu.2.2.1, fun w hw => Finset.mem_toLeft.2 (h _ hw), ?_⟩
      rintro ⟨a, ha⟩
      exact ⟨u.toRight, hu.2.2.2 ⟨a, Finset.mem_toRight.2 (h _ ha)⟩,
        fun a' ha' => Finset.mem_toRight.2 (h _ ha')⟩
  · rintro ⟨h0, s, h1, h2, h3, h4⟩
    refine ⟨h0, ?_⟩
    by_cases hr : ∃ a, x (Sum.inr a) ≠ 0
    · obtain ⟨r, h5, h6⟩ := h4 hr
      obtain ⟨a, ha⟩ := hr
      refine Or.inr ⟨s.disjSum r, disjSum_mem.2 ⟨⟨Sum.inr a, Finset.inr_mem_disjSum.2 (h6 a ha)⟩,
        h1, h2, fun _ => h5⟩, ?_⟩
      rintro (w | b) hk
      · exact Finset.inl_mem_disjSum.2 (h3 w hk)
      · exact Finset.inr_mem_disjSum.2 (h6 b hk)
    · by_cases hz : x = 0
      · exact Or.inl hz
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
      rcases k with w₀ | b
      · refine Or.inr ⟨s.disjSum ∅,
          disjSum_mem.2 ⟨⟨Sum.inl w₀, Finset.inl_mem_disjSum.2 (h3 w₀ hk)⟩,
          h1, h2, fun e => absurd e Finset.not_nonempty_empty⟩, ?_⟩
        rintro (w | b) hk'
        · exact Finset.inl_mem_disjSum.2 (h3 w hk')
        · exact absurd ⟨b, hk'⟩ hr
      · exact absurd ⟨b, hk⟩ hr

variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq V] [DecidableEq I] [DecidableEq W]
  {K : Cx V} {X : V → Cx I} {S : Cx W} {c : W → Finset I} {v : V}

omit [Fintype V] [DecidableEq V] in
/-- The carriers of the vertices of a simplex form a chain, so one of them contains the others. -/
theorem exists_carrier (hS : IsSpecialSubdivision (unionCx X) S c) {x : W → ℝ} (hx : x ∈ S.space) :
    ∃ b₀, x b₀ ≠ 0 ∧ ∀ b, x b ≠ 0 → c b ⊆ c b₀ := by
  obtain ⟨-, h1, t, ht, hsup⟩ := hx
  have hne : (Finset.univ.filter fun b => x b ≠ 0).Nonempty := by
    by_contra h
    have hz : ∀ b, x b = 0 := fun b => by
      by_contra hb
      exact h ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩⟩
    simp only [hz, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image _ (fun b => (c b).card) hne
  refine ⟨b₀, (Finset.mem_filter.1 hb₀).2, fun b hb => ?_⟩
  have hp : {b, b₀} ∈ S.faces := by
    refine (S.isRelLowerSet_faces ht).2 (fun y hy => ?_) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 hy with e | hy
    · rw [e]
      exact hsup b hb
    · rw [Finset.mem_singleton.1 hy]
      exact hsup b₀ (Finset.mem_filter.1 hb₀).2
  rcases hS.chain b b₀ hp with e | e
  · exact e
  · exact (Finset.eq_of_subset_of_card_le e
      (hmax b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))).symm.subset

theorem isPLHomeo_extend (hv : {v} ∈ K.faces) (hS : IsSpecialSubdivision (unionCx X) S c)
    {f : (W → ℝ) → I → ℝ} {g : (I → ℝ) → W → ℝ} (h : IsPLHomeo f g S.space (unionCx X).space)
    (hf : ∀ x ∈ S.space, ∀ s ∈ (unionCx X).faces, (∀ b, x b ≠ 0 → c b ⊆ s) ↔
      ∀ i, f x i ≠ 0 → i ∈ s) :
    IsPLHomeo (extend V (hom f)) (extend V (hom g)) (vertexLink K (subdivide X S c) v).cone
      (vertexLink K X v).cone := by
  have h' : IsPLHomeo g f (unionCx X).space S.space :=
    ⟨h.mapsTo_inv, h.mapsTo, h.right_inv, h.left_inv, h.affine_inv, h.affine⟩
  -- the coordinates on the right lie in the cones over `S` and over the union
  have r1 : ∀ x ∈ (vertexLink K (subdivide X S c) v).cone, (fun b => x (Sum.inr b)) ∈ S.cone := by
    intro x hx
    obtain ⟨h0, s, -, -, -, h4⟩ := (mem_cone_iff hv).1 hx
    refine ⟨fun b => h0 _, ?_⟩
    by_cases hr : ∃ b, x (Sum.inr b) ≠ 0
    · obtain ⟨r, h5, h6⟩ := h4 hr
      exact Or.inr ⟨r, (h5 v (Finset.mem_insert_self _ _)).1, h6⟩
    · refine Or.inl (funext fun b => ?_)
      by_contra hb
      exact hr ⟨b, hb⟩
  have r2 : ∀ x ∈ (vertexLink K X v).cone, (fun i => x (Sum.inr i)) ∈ (unionCx X).cone := by
    intro x hx
    obtain ⟨h0, s, -, -, -, h4⟩ := (mem_cone_iff hv).1 hx
    refine ⟨fun b => h0 _, ?_⟩
    by_cases hr : ∃ i, x (Sum.inr i) ≠ 0
    · obtain ⟨r, h5, h6⟩ := h4 hr
      exact Or.inr ⟨r, ⟨v, h5 v (Finset.mem_insert_self _ _)⟩, h6⟩
    · refine Or.inl (funext fun b => ?_)
      by_contra hb
      exact hr ⟨b, hb⟩
  -- a nonzero value comes from a nonzero argument
  have nz : ∀ {A' B' : Type} [Fintype A'] (p : (A' → ℝ) → B' → ℝ) (z : A' → ℝ),
      (∃ b, hom p z b ≠ 0) → z ≠ 0 := by
    rintro A' B' _ p z ⟨b, hb⟩ e
    rw [e, hom_zero] at hb
    exact hb rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    piecewiseAffine_extend (piecewiseAffine_hom h.affine) r1,
    piecewiseAffine_extend (piecewiseAffine_hom h'.affine) r2⟩
  · have hz := r1 x hx
    obtain ⟨h0, s, h1, h2, h3, h4⟩ := (mem_cone_iff hv).1 hx
    refine (mem_cone_iff hv).2 ⟨?_, s, h1, h2, h3, fun hne => ?_⟩
    · rintro (w | i)
      · exact h0 _
      · exact (hom_spec h hz).1.1 i
    · have h00 : (fun b => x (Sum.inr b)) ≠ 0 := nz f _ hne
      obtain ⟨-, hu⟩ := unit_mem hz h00
      obtain ⟨b, hb⟩ := Function.ne_iff.1 h00
      obtain ⟨r, h5, h6⟩ := h4 ⟨b, hb⟩
      obtain ⟨b₀, hb₀, hmax⟩ := exists_carrier hS hu
      have hb₀' : x (Sum.inr b₀) ≠ 0 := by
        intro e
        apply hb₀
        show (∑ b, x (Sum.inr b))⁻¹ * x (Sum.inr b₀) = 0
        rw [e, mul_zero]
      refine ⟨c b₀, fun w hw => (h5 w hw).2 b₀ (h6 b₀ hb₀'), fun i hi => ?_⟩
      refine (hf _ hu (c b₀) (hS.carrier b₀)).1 hmax i fun e => hi ?_
      show (∑ b, x (Sum.inr b)) * f ((∑ b, x (Sum.inr b))⁻¹ • fun b => x (Sum.inr b)) i = 0
      rw [e, mul_zero]
  · have hz := r2 x hx
    obtain ⟨h0, s, h1, h2, h3, h4⟩ := (mem_cone_iff hv).1 hx
    refine (mem_cone_iff hv).2 ⟨?_, s, h1, h2, h3, fun hne => ?_⟩
    · rintro (w | b)
      · exact h0 _
      · exact (hom_spec h' hz).1.1 b
    · have h00 : (fun i => x (Sum.inr i)) ≠ 0 := nz g _ hne
      obtain ⟨-, hu⟩ := unit_mem hz h00
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h00
      obtain ⟨r, h5, h6⟩ := h4 ⟨i, hi⟩
      have hy := h.mapsTo_inv hu
      have hr : r ∈ (unionCx X).faces := ⟨v, h5 v (Finset.mem_insert_self _ _)⟩
      have key := (hf _ hy r hr).2 fun i hi => h6 i fun e => hi (by
        rw [h.right_inv _ hu]
        show (∑ i, x (Sum.inr i))⁻¹ * x (Sum.inr i) = 0
        rw [e, mul_zero])
      obtain ⟨-, -, t, ht, hsup⟩ := hy
      obtain ⟨b₀, hb₀⟩ := hne
      have hgb : ∀ b, extend V (hom g) x (Sum.inr b) ≠ 0 →
          g ((∑ i, x (Sum.inr i))⁻¹ • fun i => x (Sum.inr i)) b ≠ 0 := by
        intro b hb e
        apply hb
        show (∑ i, x (Sum.inr i)) * g ((∑ i, x (Sum.inr i))⁻¹ • fun i => x (Sum.inr i)) b = 0
        rw [e, mul_zero]
      refine ⟨t.filter fun b => g ((∑ i, x (Sum.inr i))⁻¹ • fun i => x (Sum.inr i)) b ≠ 0,
        fun w hw => ⟨(S.isRelLowerSet_faces ht).2 (Finset.filter_subset _ _)
          ⟨b₀, Finset.mem_filter.2 ⟨hsup _ (hgb b₀ hb₀), hgb b₀ hb₀⟩⟩, fun b hb => ?_⟩,
        fun b hb => Finset.mem_filter.2 ⟨hsup _ (hgb b hb), hgb b hb⟩⟩
      exact ((X w).isRelLowerSet_faces (h5 w hw)).2 (key b (Finset.mem_filter.1 hb).2)
        ((unionCx X).isRelLowerSet_faces (hS.carrier b)).1
  · funext k
    rcases k with w | b
    · rfl
    · exact congrFun (hom_spec h (r1 x hx)).2 b
  · funext k
    rcases k with w | i
    · rfl
    · exact congrFun (hom_spec h' (r2 x hx)).2 i

end

end Links

theorem IsPLHomeo.trans {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → E} {s : Set E} {t : Set F} {f' : F → G} {g' : G → F} {r : Set G}
    (h : IsPLHomeo f g s t) (h' : IsPLHomeo f' g' t r) :
    IsPLHomeo (fun x => f' (f x)) (fun z => g (g' z)) s r where
  mapsTo x hx := h'.mapsTo (h.mapsTo hx)
  mapsTo_inv z hz := h.mapsTo_inv (h'.mapsTo_inv hz)
  left_inv x hx := by
    show g (g' (f' (f x))) = x
    rw [h'.left_inv _ (h.mapsTo hx), h.left_inv x hx]
  right_inv z hz := by
    show f' (f (g (g' z))) = z
    rw [h.right_inv _ (h'.mapsTo_inv hz), h'.right_inv z hz]
  affine := h'.affine.comp h.affine h.mapsTo
  affine_inv := h.affine_inv.comp h'.affine_inv h'.mapsTo_inv

/-- **Part 7a.** -/
theorem linksAfterSubdivision : LinksAfterSubdivision := by
  intro V I W _ _ _ _ _ _ K X S c h3 hK hX hS v
  refine ⟨Links.isGoodLink h3 (hK v) hX hS, ?_⟩
  obtain ⟨f, g, h, hf⟩ := hS.realization
  obtain ⟨f', g', h'⟩ := hX.sphere v
  exact ⟨_, _, (Links.isPLHomeo_extend (hK v) hS h hf).trans h'⟩

end SmoothCAT
