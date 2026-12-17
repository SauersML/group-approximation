import GroupApproximation.SmoothCAT.Parts

/-!
# Labellings of the edges of a complex, and covering spaces

Let `K` be a finite complex. `IsCocycle K lab` says that `lab v w` are labels of the oriented edges
of `K` in a group, with product `1` around each triangle.

* `exists_cocycle`: let `cov : X → M` be a covering on which a group `Γ` acts, freely and transitively
  on the fibres, and let `i` be a continuous map from the realization of `K` to `M`. Over the open star
  of each vertex `i` has a lift to `X`, and two lifts differ by an element of `Γ`. These elements form
  a labelling.
* `exists_lift_of_potential`: if this labelling comes from a function `p` on the vertices, so that
  `lab v w = p v * (p w)⁻¹` for each edge, then `i` has a lift to `X`.
* `exists_potential_of_lift`: if the realization of `K` is a retract of a simply connected space `X`
  up to a lift, then EVERY labelling in any group comes from a function on the vertices.

So a labelling that does not come from a function on the vertices shows that the realization of `K`
is not simply connected. The fundamental group itself is not used.
-/

open scoped Topology

namespace SmoothCAT

/-- Labels of the oriented edges of `K`, with product `1` around each triangle. -/
structure IsCocycle {V Γ : Type*} [DecidableEq V] [Group Γ] (K : Cx V) (lab : V → V → Γ) : Prop where
  self : ∀ v, lab v v = 1
  mul : ∀ v w x, {v, w, x} ∈ K.faces → lab v w * lab w x = lab v x

/-! ### Open stars -/

section Star

variable {V : Type*} [Fintype V]

/-- The points of the realization at which all coordinates from `s` are not zero. For a simplex `s`
this is the open star of `s`. -/
def Cx.star (K : Cx V) (s : Finset V) : Set K.space :=
  {x | ∀ v ∈ s, (x : V → ℝ) v ≠ 0}

theorem star_mono {K : Cx V} {s t : Finset V} (h : s ⊆ t) : K.star t ⊆ K.star s :=
  fun _ hx v hv => hx v (h hv)

theorem isOpen_star (K : Cx V) (s : Finset V) : IsOpen (K.star s) := by
  have e : K.star s = ⋂ v ∈ s, {x : K.space | (x : V → ℝ) v ≠ 0} := by
    ext x
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  exact isOpen_biInter_finset fun v _ =>
    isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const

theorem face_of_mem_star {K : Cx V} {x : K.space} {s : Finset V} (hs : s.Nonempty)
    (hx : x ∈ K.star s) : s ∈ K.faces := by
  obtain ⟨-, -, t, ht, h⟩ := x.2
  have hst : s ⊆ t := fun v hv => h v (hx v hv)
  exact (K.isRelLowerSet_faces ht).2 hst hs

theorem exists_mem_star {K : Cx V} (x : K.space) : ∃ v, x ∈ K.star {v} := by
  obtain ⟨-, e, -⟩ := x.2
  obtain ⟨v, hv⟩ : ∃ v, (x : V → ℝ) v ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun v _ => h v] at e
    exact zero_ne_one e
  exact ⟨v, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hv⟩

/-- The barycentre of a simplex. -/
theorem exists_weights {s : Finset V} (hs : s.Nonempty) : ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧
    ∑ v, b v = 1 ∧ (∀ v ∈ s, 0 < b v) ∧ ∀ v, v ∉ s → b v = 0 := by
  classical
  have n : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have pos : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 n
  obtain ⟨b, b1, b0⟩ : ∃ b : V → ℝ, (∀ v ∈ s, b v = (s.card : ℝ)⁻¹) ∧ ∀ v, v ∉ s → b v = 0 :=
    ⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0, fun v h => if_pos h, fun v h => if_neg h⟩
  refine ⟨b, fun v => ?_, ?_, fun v h => ?_, b0⟩
  · by_cases h : v ∈ s
    · rw [b1 v h]
      exact pos.le
    · rw [b0 v h]
  · have e : ∑ v, b v = ∑ _v ∈ s, (s.card : ℝ)⁻¹ :=
      (Finset.sum_subset (Finset.subset_univ s) fun v _ h => b0 v h).symm.trans
        (Finset.sum_congr rfl b1)
    rw [e, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ n.ne']
  · rw [b1 v h]
    exact pos

theorem star_nonempty {K : Cx V} {s : Finset V} (hs : s ∈ K.faces) : (K.star s).Nonempty := by
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_weights (K.isRelLowerSet_faces hs).1
  exact ⟨⟨b, b1, b2, s, hs, fun v hv => not_not.1 fun k => hv (b4 v k)⟩, fun v hv => (b3 v hv).ne'⟩

/-- Open stars are star-shaped about the barycentre, so they are connected. -/
theorem isPreconnected_star (K : Cx V) {s : Finset V} (hs : s.Nonempty) :
    IsPreconnected (K.star s) := by
  rcases (K.star s).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact isPreconnected_empty
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_weights hs
  have key : StarConvex ℝ b (Subtype.val '' K.star s) := by
    rintro z ⟨⟨y, y1, y2, t, ht, y3⟩, hy, rfl⟩ α β hα hβ hαβ
    have hy' : ∀ v ∈ s, y v ≠ 0 := hy
    have ev : ∀ v, (α • b + β • y) v = α * b v + β * y v := fun _ => rfl
    refine ⟨⟨α • b + β • y, fun v => ?_, ?_, t, ht, fun v hv => ?_⟩, fun v hv => ?_, rfl⟩
    · rw [ev]
      exact add_nonneg (mul_nonneg hα (b1 v)) (mul_nonneg hβ (y1 v))
    · simp only [ev]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b2, y2, mul_one, mul_one, hαβ]
    · by_contra h
      apply hv
      have hy0 : y v = 0 := not_not.1 fun k => h (y3 v k)
      rw [ev, b4 v fun k => h (y3 v (hy' v k)), hy0, mul_zero, mul_zero, add_zero]
    · have p1 : 0 < y v := lt_of_le_of_ne (y1 v) (Ne.symm (hy' v hv))
      have p2 : 0 < α * b v + β * y v := by
        rcases hα.eq_or_lt with h | h
        · have h1 : β = 1 := by linarith
          rw [← h, h1]
          linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos h (b3 v hv)) (mul_nonneg hβ p1.le)
      exact p2.ne'
  obtain ⟨-, -, t, ht, y3⟩ := x.2
  have hb : b ∈ Subtype.val '' K.star s :=
    ⟨⟨b, b1, b2, t, ht, fun v hv => y3 v (hx v (not_not.1 fun k => hv (b4 v k)))⟩,
      fun v hv => (b3 v hv).ne', rfl⟩
  exact (key.isPathConnected hb).isConnected.isPreconnected

end Star

/-! ### Lifts over the open stars -/

section Lifts

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Cx V}

/-- The segment from a vertex to a point of its open star lies in the realization. -/
theorem segment_mem_space {v : V} {x : V → ℝ} (hx : x ∈ K.space) (hv : x v ≠ 0) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (fun w => (1 - t) * (Pi.single v 1 : V → ℝ) w + t * x w) ∈ K.space := by
  obtain ⟨x1, x2, s, hs, x3⟩ := hx
  have e0 : ∀ w, 0 ≤ (Pi.single v 1 : V → ℝ) w := by
    intro w
    rw [Pi.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  refine ⟨fun w => ?_, ?_, s, hs, fun w hw => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (e0 w)) (mul_nonneg h0 (x1 w))
  · show ∑ w, ((1 - t) * (Pi.single v 1 : V → ℝ) w + t * x w) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x2, Finset.sum_pi_single',
      if_pos (Finset.mem_univ v)]
    ring
  · by_contra h
    apply hw
    have n : w ≠ v := fun e => h (by rw [e]; exact x3 v hv)
    have hx0 : x w = 0 := not_not.1 fun k => h (x3 w k)
    show (1 - t) * (Pi.single v 1 : V → ℝ) w + t * x w = 0
    rw [Pi.single_eq_of_ne n, hx0, mul_zero, mul_zero, add_zero]

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {cov : X → M}

/-- Over the open star of a vertex a map to the base of a covering has a lift. -/
theorem exists_lift_star (hcov : IsCoveringMap cov) (hs : Function.Surjective cov)
    (i : C(K.space, M)) {v : V} (hv : {v} ∈ K.faces) :
    ∃ σ : K.space → X, ContinuousOn σ (K.star {v}) ∧ ∀ x ∈ K.star {v}, cov (σ x) = i x := by
  classical
  have pv : ∀ x : K.star {v}, ((x : K.space) : V → ℝ) v ≠ 0 := fun x =>
    x.2 v (Finset.mem_singleton_self v)
  -- the segments from the vertex to the points of the star
  obtain ⟨S, hS⟩ : ∃ S : C(unitInterval × K.star {v}, K.space), ∀ t x,
      ((S (t, x) : K.space) : V → ℝ) = fun w => (1 - (t : ℝ)) * (Pi.single v 1 : V → ℝ) w +
        (t : ℝ) * ((x : K.space) : V → ℝ) w := by
    refine ⟨⟨fun p => ⟨fun w => (1 - (p.1 : ℝ)) * (Pi.single v 1 : V → ℝ) w +
      (p.1 : ℝ) * ((p.2 : K.space) : V → ℝ) w,
      segment_mem_space p.2.1.2 (pv p.2) p.1.2.1 p.1.2.2⟩, ?_⟩, fun _ _ => rfl⟩
    refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    have c1 : Continuous fun p : unitInterval × K.star {v} => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have c2 : Continuous fun p : unitInterval × K.star {v} => ((p.2 : K.space) : V → ℝ) w :=
      (continuous_apply w).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub c1).mul continuous_const).add (c1.mul c2)
  have s0 : ∀ x y, S (0, x) = S (0, y) := fun x y => Subtype.ext (by
    rw [hS, hS]
    funext w
    simp)
  have s1 : ∀ x : K.star {v}, S (1, x) = (x : K.space) := fun x => Subtype.ext (by
    rw [hS]
    funext w
    simp)
  obtain ⟨x₀, hx₀⟩ := star_nonempty hv
  obtain ⟨e, he⟩ := hs (i (S (0, ⟨x₀, hx₀⟩)))
  have H0 : ∀ a, (i.comp S) (0, a) = cov ((ContinuousMap.const (K.star {v}) e) a) := by
    intro a
    show i (S (0, a)) = cov e
    rw [he, s0 a ⟨x₀, hx₀⟩]
  obtain ⟨L, hL⟩ : ∃ L : C(unitInterval × K.star {v}, X), ∀ p, cov (L p) = i (S p) :=
    ⟨hcov.liftHomotopy (i.comp S) (ContinuousMap.const (K.star {v}) e) H0,
      congrFun (hcov.liftHomotopy_lifts (i.comp S) (ContinuousMap.const (K.star {v}) e) H0)⟩
  refine ⟨fun x => if h : x ∈ K.star {v} then L (1, ⟨x, h⟩) else e, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have c : Continuous fun x : K.star {v} => L (1, x) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    refine c.congr fun x => ?_
    have e1 : (if h : (x : K.space) ∈ K.star {v} then L (1, ⟨x, h⟩) else e) = L (1, ⟨x, x.2⟩) :=
      dif_pos x.2
    exact e1.symm
  · have e1 : (if h : x ∈ K.star {v} then L (1, ⟨x, h⟩) else e) = L (1, ⟨x, hx⟩) := dif_pos hx
    exact (congrArg cov e1).trans ((hL _).trans (congrArg i (s1 ⟨x, hx⟩)))

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- The lifts over the open stars differ by a labelling. -/
theorem exists_cocycle (hcov : IsCoveringMap cov) (hs : Function.Surjective cov)
    (i : C(K.space, M)) (hv : ∀ v, {v} ∈ K.faces) (hdeck : ∀ (g : Γ) (x : X), cov (g • x) = cov x)
    (htrans : ∀ x y : X, cov x = cov y → ∃ g : Γ, x = g • y)
    (hfree : ∀ (g : Γ) (x : X), g • x = x → g = 1) :
    ∃ (σ : V → K.space → X) (lab : V → V → Γ), IsCocycle K lab ∧
      (∀ v, ContinuousOn (σ v) (K.star {v})) ∧ (∀ v, ∀ x ∈ K.star {v}, cov (σ v x) = i x) ∧
      ∀ v w, ∀ x ∈ K.star {v, w}, σ v x = lab v w • σ w x := by
  choose σ hσ hi using fun v => exists_lift_star hcov hs i (hv v)
  have ex : ∀ v w, ∃ g : Γ, ∀ x ∈ K.star {v, w}, σ v x = g • σ w x := by
    intro v w
    rcases (K.star {v, w}).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨1, fun x hx => absurd hx (by rw [h]; exact Set.notMem_empty x)⟩
    have sv : K.star {v, w} ⊆ K.star {v} := star_mono (by simp)
    have sw : K.star {v, w} ⊆ K.star {w} := star_mono (by simp)
    obtain ⟨g, hg⟩ := htrans (σ v a) (σ w a) ((hi v a (sv ha)).trans (hi w a (sw ha)).symm)
    have k : Set.EqOn (σ v) (fun x => g • σ w x) (K.star {v, w}) :=
      hcov.eqOn_of_comp_eqOn (isPreconnected_star K (Finset.insert_nonempty v {w}))
        ((hσ v).mono sv) (((hσ w).mono sw).const_smul g) (fun x hx => by
          show cov (σ v x) = cov (g • σ w x)
          rw [hdeck, hi v x (sv hx), hi w x (sw hx)]) ha hg
    exact ⟨g, fun x hx => k hx⟩
  choose lab hlab using ex
  refine ⟨σ, lab, ⟨fun v => ?_, fun v w x h => ?_⟩, hσ, hi, hlab⟩
  · obtain ⟨a, ha⟩ := star_nonempty (hv v)
    have ha' : a ∈ K.star {v, v} := by
      rw [Finset.pair_eq_singleton]
      exact ha
    exact hfree _ (σ v a) (hlab v v a ha').symm
  · obtain ⟨a, ha⟩ := star_nonempty h
    have h1 := hlab v w a (star_mono (Finset.insert_subset_insert v (by simp)) ha)
    have h2 := hlab w x a (star_mono (Finset.subset_insert v {w, x}) ha)
    have h3 := hlab v x a
      (star_mono (Finset.insert_subset_insert v (Finset.subset_insert w {x})) ha)
    have k : ((lab v x)⁻¹ * (lab v w * lab w x)) • σ x a = σ x a := by
      rw [mul_smul, mul_smul, ← h2, ← h1, h3, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree _ _ k)).symm

/-- If the labelling comes from a function on the vertices, then the lifts over the open stars can be
glued. -/
theorem exists_lift_of_potential {i : C(K.space, M)}
    (hdeck : ∀ (g : Γ) (x : X), cov (g • x) = cov x) {σ : V → K.space → X} {lab : V → V → Γ}
    (hσ : ∀ v, ContinuousOn (σ v) (K.star {v})) (hi : ∀ v, ∀ x ∈ K.star {v}, cov (σ v x) = i x)
    (hlab : ∀ v w, ∀ x ∈ K.star {v, w}, σ v x = lab v w • σ w x) {p : V → Γ}
    (hp : ∀ v w, {v, w} ∈ K.faces → lab v w = p v * (p w)⁻¹) :
    ∃ G : C(K.space, X), ∀ x, cov (G x) = i x := by
  choose u hu using exists_mem_star (K := K)
  have key : ∀ v, ∀ x ∈ K.star {v}, (p (u x))⁻¹ • σ (u x) x = (p v)⁻¹ • σ v x := by
    intro v x hx
    have hx' : x ∈ K.star {u x, v} := by
      intro w hw
      rcases Finset.mem_insert.1 hw with e | hw
      · rw [e]
        exact hu x _ (Finset.mem_singleton_self _)
      · exact hx w hw
    rw [hlab (u x) v x hx', hp _ _ (face_of_mem_star (Finset.insert_nonempty _ _) hx'), mul_smul,
      inv_smul_smul]
  refine ⟨⟨fun x => (p (u x))⁻¹ • σ (u x) x, continuous_iff_continuousAt.2 fun x => ?_⟩,
    fun x => ?_⟩
  · have c : ContinuousOn (fun y => (p (u y))⁻¹ • σ (u y) y) (K.star {u x}) :=
      ((hσ (u x)).const_smul (p (u x))⁻¹).congr fun y hy => key (u x) y hy
    exact c.continuousAt ((isOpen_star K _).mem_nhds (hu x))
  · show cov ((p (u x))⁻¹ • σ (u x) x) = i x
    rw [hdeck, hi _ x (hu x)]

end Lifts

/-! ### Labellings of a complex that a simply connected space retracts onto -/

/-- If the identity of the realization of `K` factors through a simply connected space, then every
labelling comes from a function on the vertices. -/
theorem exists_potential_of_lift {V : Type*} [Fintype V] [DecidableEq V] {K : Cx V} {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (G : C(K.space, X))
    (r : C(X, K.space)) (hr : ∀ x, r (G x) = x) {Γ : Type*} [Group Γ] {lab : V → V → Γ}
    (hl : IsCocycle K lab) :
    ∃ p : V → Γ, ∀ v w, {v, w} ∈ K.faces → lab v w = p v * (p w)⁻¹ := by
  letI : TopologicalSpace Γ := ⊥
  haveI : DiscreteTopology Γ := ⟨rfl⟩
  choose u hu using exists_mem_star (K := K)
  have three : ∀ (v w x : V) (a : K.space), a ∈ K.star {v} → a ∈ K.star {w} → a ∈ K.star {x} →
      {v, w, x} ∈ K.faces := by
    intro v w x a h1 h2 h3
    refine face_of_mem_star (x := a) (Finset.insert_nonempty _ _) fun z hz => ?_
    rcases Finset.mem_insert.1 hz with e | hz
    · rw [e]
      exact h1 _ (Finset.mem_singleton_self _)
    · rcases Finset.mem_insert.1 hz with e | hz
      · rw [e]
        exact h2 _ (Finset.mem_singleton_self _)
      · exact h3 z hz
  have hc : ∀ v w, Continuous fun q : K.space × Γ => lab w v * q.2 := fun v w =>
    (continuous_of_discreteTopology (f := fun g : Γ => lab w v * g)).comp continuous_snd
  -- the covering of `K` that belongs to the labelling
  let Z : FiberBundleCore V K.space Γ :=
    { baseSet := fun v => K.star {v}
      isOpen_baseSet := fun v => isOpen_star K {v}
      indexAt := u
      mem_baseSet_at := hu
      coordChange := fun v w _ g => lab w v * g
      coordChange_self := fun v x _ g => by
        show lab v v * g = g
        rw [hl.self, one_mul]
      continuousOn_coordChange := fun v w => (hc v w).continuousOn
      coordChange_comp := fun v w z x hx g => by
        show lab z w * (lab w v * g) = lab z v * g
        rw [← mul_assoc, hl.mul z w v (three z w v x hx.2 hx.1.2 hx.1.1)] }
  have cZ : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Γ) (E := Z.Fiber)
  obtain ⟨a⟩ : Nonempty X := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    cZ.existsUnique_continuousMap_lifts r a (⟨r a, (1 : Γ)⟩ : Z.TotalSpace) rfl
  have s1 : ∀ x, (L (G x)).1 = x := fun x => (congrFun hL (G x)).trans (hr x)
  -- the coordinate of the section over the star of `v`
  obtain ⟨q, hq⟩ : ∃ q : V → K.space → Γ, ∀ v x, q v x = (Z.localTriv v (L (G x))).2 :=
    ⟨_, fun _ _ => rfl⟩
  have rel : ∀ v w x, x ∈ K.star {v} → x ∈ K.star {w} → q v x = lab v w * q w x := by
    intro v w x hx hy
    have e : ∀ (z : V) (y : Z.TotalSpace), (Z.localTriv z y).2 = lab z (u y.1) * (show Γ from y.2) :=
      fun _ _ => rfl
    have m1 : (L (G x)).1 ∈ K.star {v} := by
      rw [s1]
      exact hx
    have m2 : (L (G x)).1 ∈ K.star {w} := by
      rw [s1]
      exact hy
    rw [hq, hq, e, e, ← mul_assoc, hl.mul v w _ (three v w _ _ m1 m2 (hu _))]
  have cq : ∀ v, ContinuousOn (q v) (K.star {v}) := by
    intro v
    have c1 : ContinuousOn (fun x => Z.localTriv v (L (G x))) (K.star {v}) :=
      (Z.localTriv v).continuousOn.comp (L.continuous.comp G.continuous).continuousOn fun x hx =>
        (Z.mem_localTriv_source v _).2 (show (L (G x)).1 ∈ K.star {v} by
          rw [s1]
          exact hx)
    exact (continuous_snd.comp_continuousOn c1).congr fun x _ => hq v x
  have ex : ∀ v, ∃ g, ∀ x ∈ K.star {v}, q v x = g := by
    intro v
    rcases (K.star {v}).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · exact ⟨1, fun x hx => absurd hx (by rw [h]; exact Set.notMem_empty x)⟩
    · exact ⟨q v b, fun x hx =>
        (isPreconnected_star K (Finset.singleton_nonempty v)).constant (cq v) hx hb⟩
  choose p hp using ex
  refine ⟨p, fun v w hvw => ?_⟩
  obtain ⟨b, hb⟩ := star_nonempty hvw
  have b1 : b ∈ K.star {v} := star_mono (by simp) hb
  have b2 : b ∈ K.star {w} := star_mono (by simp) hb
  have k := rel v w b b1 b2
  rw [hp v b b1, hp w b b2] at k
  exact eq_mul_inv_of_mul_eq k.symm

end SmoothCAT
