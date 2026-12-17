import GroupApproximation.SmoothCAT.LocalGeodesic

/-!
# The space of local geodesics from one point

Let `Y` be complete and locally Hadamard (`Loc Y r`). The space `Dev y₀` of all local geodesics
`[0,1] → Y` from `y₀`, with the metric of uniform convergence, is the model of the universal cover in
the theorem of Cartan and Hadamard; the covering map takes a local geodesic to its end.

* `Lifts p ρ`: the map `p` preserves distances below `2 ρ`, and points at distance less than `ρ` from
  `p a` have lifts at the same distance from `a`. Such a map is a covering map
  (`Lifts.isCoveringMap`), and its domain inherits completeness and `Loc`.
* `Loc.lifts`: the end map of `Dev y₀` has this property.
* `contractible_dev`: `Dev y₀` is contractible.
* `Loc.exists_LG`, `Loc.unique_LG`: if `Y` is simply connected, any two points are joined by exactly
  one local geodesic.
-/

open Set Filter Topology
open scoped unitInterval

namespace SmoothCAT

/-! ### Locally isometric maps with lifts -/

/-- `p` preserves small distances, and points close to `p a` have lifts close to `a`. -/
structure Lifts {E Y : Type*} [MetricSpace E] [MetricSpace Y] (p : E → Y) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  iso : ∀ a b : E, dist a b < 2 * ρ → dist (p a) (p b) = dist a b
  lift : ∀ (a : E) (q : Y), dist (p a) q < ρ → ∃ b, p b = q ∧ dist a b = dist (p a) q

namespace Lifts

variable {E Y : Type*} [MetricSpace E] [MetricSpace Y] {p : E → Y} {ρ r : ℝ}

theorem eq_of (H : Lifts p ρ) {a b : E} (hd : dist a b < 2 * ρ) (e : p a = p b) : a = b := by
  have k := H.iso a b hd
  rw [e, dist_self] at k
  exact dist_eq_zero.1 k.symm

theorem continuous (H : Lifts p ρ) : Continuous p := by
  have hρ := H.pos
  refine Metric.continuous_iff.2 fun b ε hε =>
    ⟨min ε (2 * ρ), lt_min hε (by linarith), fun a ha => ?_⟩
  rw [H.iso a b (ha.trans_le (min_le_right _ _))]
  exact ha.trans_le (min_le_left _ _)

theorem loc (H : Lifts p ρ) (h : Loc Y r) (hr : ρ ≤ r) : Loc E ρ where
  pos := H.pos
  seg x y hd t ht := by
    have hρ := H.pos
    have e := H.iso x y (by linarith)
    have t1 := mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) ht.2
    obtain ⟨m, m1, m2⟩ := h.seg (p x) (p y) (by linarith) t ht
    rw [e] at m1 m2
    obtain ⟨n, n1, n2⟩ := H.lift x m (by linarith)
    rw [m1] at n2
    refine ⟨n, n2, ?_⟩
    have k := H.iso n y (by linarith [dist_triangle_left n y x])
    rw [n1] at k
    rw [← k, m2]
  stewart x y m z t ht hd hx hy hm := by
    have hρ := H.pos
    obtain ⟨hm1, hm2⟩ := hm
    have t1 := mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) ht.2
    have t2 := mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) (Loc.one_sub_mem ht).2
    have e1 := H.iso x y (by linarith)
    have e2 := H.iso z x (by linarith)
    have e3 := H.iso z y (by linarith)
    have e4 := H.iso x m (by linarith)
    have e5 := H.iso m y (by linarith)
    have e6 := H.iso z m (by linarith [dist_triangle z x m])
    have k := h.stewart (p x) (p y) (p m) (p z) t ht (by linarith) (by linarith) (by linarith)
      ⟨by rw [e4, e1, hm1], by rw [e5, e1, hm2]⟩
    rw [e1, e2, e3, e6] at k
    exact k

theorem complete [CompleteSpace Y] (H : Lifts p ρ) : CompleteSpace E := by
  have hρ := H.pos
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have cu : CauchySeq fun n => p (u n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := hu (min ε (2 * ρ)) (lt_min hε (by linarith))
    refine ⟨M, fun m hm n hn => ?_⟩
    have k := hM m hm n hn
    rw [H.iso _ _ (k.trans_le (min_le_right _ _))]
    exact k.trans_le (min_le_left _ _)
  obtain ⟨N, hN⟩ := hu (ρ / 2) (half_pos hρ)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete cu
  have dq : dist (p (u N)) q ≤ ρ / 2 := by
    refine le_of_tendsto (tendsto_const_nhds.dist hq) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have k := hN N le_rfl n hn
    change dist (p (u N)) (p (u n)) ≤ ρ / 2
    rw [H.iso _ _ (by linarith)]
    exact k.le
  obtain ⟨b, hb, db⟩ := H.lift (u N) q (by linarith)
  refine ⟨b, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hq ⊢
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have k := hN N le_rfl n hn
  change dist (p (u n)) q = dist (u n) b
  rw [← hb]
  exact H.iso _ _ (by linarith [dist_triangle_left (u n) b (u N)])

theorem surjective [PreconnectedSpace Y] [Nonempty E] (H : Lifts p ρ) : Function.Surjective p := by
  have hρ := H.pos
  have cl : IsClopen (range p) := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro q hq
      refine ⟨ρ, hρ, fun _ hq' hq'' => hq ?_⟩
      obtain ⟨a, rfl⟩ := hq''
      obtain ⟨b, hb, -⟩ := H.lift a q hq'
      exact ⟨b, hb⟩
    · rw [Metric.isOpen_iff]
      rintro _ ⟨a, rfl⟩
      refine ⟨ρ, hρ, fun q hq => ?_⟩
      obtain ⟨b, hb, -⟩ := H.lift a q (by rw [dist_comm]; exact hq)
      exact ⟨b, hb⟩
  exact range_eq_univ.1 (cl.eq_univ (range_nonempty p))

theorem isCoveringMap (H : Lifts p ρ) : IsCoveringMap p := by
  have hρ := H.pos
  intro x
  have disc : DiscreteTopology (p ⁻¹' {x}) := by
    refine DiscreteTopology.of_forall_le_dist (r := 2 * ρ) (by linarith) fun a b hab => ?_
    change 2 * ρ ≤ dist (a : E) (b : E)
    by_contra hn
    rw [not_le] at hn
    have ea : p a = x := a.2
    have eb : p b = x := b.2
    exact hab (Subtype.ext (H.eq_of hn (ea.trans eb.symm)))
  -- the lift of a point `u` near `x`, close to a given lift of `x`
  have s : ∀ z : Metric.ball x (ρ / 2) × (p ⁻¹' {x}),
      ∃ e, p e = z.1 ∧ dist (z.2 : E) e < ρ / 2 := by
    rintro ⟨⟨u, hu⟩, ⟨b, hb⟩⟩
    have hu' : dist u x < ρ / 2 := hu
    have hb' : p b = x := hb
    obtain ⟨e, he, hd⟩ := H.lift b u (by rw [hb', dist_comm]; linarith)
    refine ⟨e, he, ?_⟩
    rw [hb', dist_comm x u] at hd
    exact hd.trans_lt hu'
  -- the lift of `x` close to a given point over the ball
  have t : ∀ e : p ⁻¹' Metric.ball x (ρ / 2), ∃ b, p b = x ∧ dist b (e : E) < ρ / 2 := by
    rintro ⟨e, he⟩
    have he' : dist (p e) x < ρ / 2 := he
    obtain ⟨b, hb, hd⟩ := H.lift e x (by linarith)
    refine ⟨b, hb, ?_⟩
    rw [dist_comm] at hd
    exact hd.trans_lt he'
  choose S S1 S2 using s
  choose T T1 T2 using t
  have mS : ∀ z, S z ∈ p ⁻¹' Metric.ball x (ρ / 2) := fun z => by
    rw [mem_preimage, S1]
    exact z.1.2
  have cP : Continuous fun e : p ⁻¹' Metric.ball x (ρ / 2) =>
      (⟨p e, e.2⟩ : Metric.ball x (ρ / 2)) :=
    (H.continuous.comp continuous_subtype_val).subtype_mk _
  have cT : Continuous fun e : p ⁻¹' Metric.ball x (ρ / 2) =>
      (⟨T e, T1 e⟩ : p ⁻¹' {x}) := by
    refine Metric.continuous_iff.2 fun b ε hε => ⟨ρ / 2, half_pos hρ, fun a ha => ?_⟩
    have ha' : dist (a : E) b < ρ / 2 := ha
    have ta := T2 a
    have tb := T2 b
    rw [dist_comm] at tb
    have e : T a = T b := H.eq_of (by linarith [dist_triangle4 (T a) (a : E) b (T b)])
      ((T1 a).trans (T1 b).symm)
    have e' : (⟨T a, T1 a⟩ : p ⁻¹' {x}) = ⟨T b, T1 b⟩ := Subtype.ext e
    change dist (⟨T a, T1 a⟩ : p ⁻¹' {x}) ⟨T b, T1 b⟩ < ε
    rw [e', dist_self]
    exact hε
  have cS : Continuous S := by
    refine Metric.continuous_iff.2 fun w ε hε => ⟨min ε ρ, lt_min hε hρ, fun z hz => ?_⟩
    have z1 : dist (z.1 : Y) w.1 ≤ dist z w := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have z2 : dist (z.2 : E) w.2 ≤ dist z w := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hz1 := hz.trans_le (min_le_left _ _)
    have hz2 := hz.trans_le (min_le_right _ _)
    have ez : p z.2 = x := z.2.2
    have ew : p w.2 = x := w.2.2
    have e : (z.2 : E) = w.2 := H.eq_of (by linarith) (ez.trans ew.symm)
    have k := S2 z
    have k' := S2 w
    rw [e] at k
    have k3 := H.iso (S z) (S w) (by linarith [dist_triangle_left (S z) (S w) (w.2 : E)])
    rw [S1, S1] at k3
    rw [← k3]
    exact z1.trans_lt hz1
  refine ⟨disc, Metric.ball x (ρ / 2), Metric.mem_ball_self (half_pos hρ), Metric.isOpen_ball,
    Metric.isOpen_ball.preimage H.continuous,
    { toFun := fun e => (⟨p e, e.2⟩, ⟨T e, T1 e⟩)
      invFun := fun z => ⟨S z, mS z⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := cP.prodMk cT
      continuous_invFun := cS.subtype_mk _ }, fun _ => rfl⟩
  · intro e
    have k1 := T2 e
    have k2 : dist (T e) (S (⟨p e, e.2⟩, ⟨T e, T1 e⟩)) < ρ / 2 := S2 (⟨p e, e.2⟩, ⟨T e, T1 e⟩)
    have k3 : dist (S (⟨p e, e.2⟩, ⟨T e, T1 e⟩)) (e : E) < 2 * ρ := by
      linarith [dist_triangle_left (S (⟨p e, e.2⟩, ⟨T e, T1 e⟩)) (e : E) (T e)]
    exact Subtype.ext (H.eq_of k3 (S1 _))
  · intro z
    have ez : p z.2 = x := z.2.2
    have k1 : dist (T ⟨S z, mS z⟩) (S z) < ρ / 2 := T2 ⟨S z, mS z⟩
    have k2 := S2 z
    have k3 : dist (T ⟨S z, mS z⟩) (z.2 : E) < 2 * ρ := by
      linarith [dist_triangle_right (T ⟨S z, mS z⟩) (z.2 : E) (S z)]
    exact Prod.ext (Subtype.ext (S1 z)) (Subtype.ext (H.eq_of k3 ((T1 _).trans ez.symm)))

end Lifts

/-- A covering of a simply connected space by a path connected one is injective. -/
theorem injective_of_simplyConnected {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [PathConnectedSpace E] [SimplyConnectedSpace Y] {p : E → Y} (cov : IsCoveringMap p) :
    Function.Injective p := by
  intro a b hab
  obtain ⟨γ⟩ := PathConnectedSpace.joined a b
  obtain ⟨α, hα⟩ : ∃ α : Path (p a) (p a), ∀ t, α t = p (γ t) :=
    ⟨(γ.map cov.continuous).cast rfl hab, fun _ => rfl⟩
  have H : ContinuousMap.HomotopicRel α.toContinuousMap (Path.refl (p a)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic α (Path.refl (p a))
  have k := cov.liftPath_apply_one_eq_of_homotopicRel H a α.source (Path.refl (p a)).source
  have e1 : γ.toContinuousMap = cov.liftPath α.toContinuousMap a α.source := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (hα t).symm, γ.source⟩
  have e2 : ContinuousMap.const I a =
      cov.liftPath (Path.refl (p a)).toContinuousMap a (Path.refl (p a)).source := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun _ => rfl, rfl⟩
  rw [← e1, ← e2] at k
  have k1 : γ 1 = a := k
  exact k1.symm.trans γ.target

/-! ### The space of local geodesics from a point -/

variable {Y : Type*} [MetricSpace Y] {y₀ : Y} {r : ℝ}

theorem LG.congr {f g : ℝ → Y} {L : ℝ} (hf : LG f L) (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) :
    LG g L := by
  obtain ⟨hL, δ, hδ, H⟩ := hf
  refine ⟨hL, δ, hδ, fun s t a b c d => ?_⟩
  rw [← h s ⟨a, b.trans c⟩, ← h t ⟨a.trans b, c⟩]
  exact H s t a b c d

/-- The local geodesics `[0,1] → Y` from `y₀`, with the metric of uniform convergence. -/
abbrev Dev (y₀ : Y) : Type _ :=
  {c : C(I, Y) // c 0 = y₀ ∧ ∃ L, LG (fun t => c (projIcc 0 1 zero_le_one t)) L}

/-- The local geodesic `c` as a function on the real line, constant outside `[0,1]`. -/
noncomputable def dfn (c : Dev y₀) (t : ℝ) : Y := c.1 (projIcc 0 1 zero_le_one t)

theorem dfn_of_mem (c : Dev y₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dfn c t = c.1 ⟨t, ht⟩ := by
  rw [dfn, projIcc_of_mem zero_le_one ht]

theorem dfn_zero (c : Dev y₀) : dfn c 0 = y₀ :=
  (dfn_of_mem c ⟨le_rfl, zero_le_one⟩).trans c.2.1

theorem dfn_LG (c : Dev y₀) : ∃ L, LG (dfn c) L := c.2.2

theorem exists_dev {g : ℝ → Y} {L : ℝ} (hg : LG g L) (h0 : g 0 = y₀) :
    ∃ c : Dev y₀, ∀ t ∈ Icc (0 : ℝ) 1, dfn c t = g t := by
  obtain ⟨c, hc⟩ : ∃ c : C(I, Y), ∀ t : I, c t = g t :=
    ⟨⟨fun t => g t, hg.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩,
      fun _ => rfl⟩
  have e : ∀ t ∈ Icc (0 : ℝ) 1, c (projIcc 0 1 zero_le_one t) = g t := fun t ht => by
    rw [projIcc_of_mem zero_le_one ht, hc]
  exact ⟨⟨c, (hc 0).trans h0, L, hg.congr fun t ht => (e t ht).symm⟩, e⟩

theorem dist_dfn_le (c c' : Dev y₀) (t : ℝ) : dist (dfn c t) (dfn c' t) ≤ dist c c' :=
  ContinuousMap.dist_apply_le_dist (f := c.1) (g := c'.1) _

theorem dist_dev_le {c c' : Dev y₀} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, dist (dfn c t) (dfn c' t) ≤ C) : dist c c' ≤ C := by
  refine (ContinuousMap.dist_le (f := c.1) (g := c'.1) hC).2 fun t => ?_
  have k := h t t.2
  rw [dfn_of_mem _ t.2, dfn_of_mem _ t.2] at k
  exact k

theorem Loc.dist_ends (h : Loc Y r) {c c' : Dev y₀} (hd : dist c c' < r / 2) :
    dist (dfn c 1) (dfn c' 1) = dist c c' := by
  obtain ⟨L, hL⟩ := dfn_LG c
  obtain ⟨L', hL'⟩ := dfn_LG c'
  have k := h.conv hL hL' fun t _ => (dist_dfn_le c c' t).trans_lt hd
  refine le_antisymm (dist_dfn_le c c' 1) (dist_dev_le dist_nonneg fun t ht => (k t ht).trans ?_)
  rw [dfn_zero, dfn_zero, dist_self, mul_zero, zero_add]
  exact mul_le_of_le_one_left dist_nonneg ht.2

/-- The end map of `Dev y₀` is locally isometric with lifts. -/
theorem Loc.lifts [CompleteSpace Y] (h : Loc Y r) (y₀ : Y) :
    Lifts (fun c : Dev y₀ => dfn c 1) (r / 32) where
  pos := by linarith [h.pos]
  iso c c' hd := h.dist_ends (by linarith [h.pos])
  lift c q hq := by
    have hr := h.pos
    have hq' : dist (dfn c 1) q < r / 32 := hq
    obtain ⟨L, hL⟩ := dfn_LG c
    obtain ⟨g, L', hg, g0, g1, hd⟩ := h.exists_near hL (p := y₀) (q := q)
      (by rw [dfn_zero, dist_self]; linarith) hq'.le
    obtain ⟨c', hc'⟩ := exists_dev hg g0
    have e1 : dfn c' 1 = q := (hc' 1 ⟨zero_le_one, le_rfl⟩).trans g1
    refine ⟨c', e1, ?_⟩
    have k : dist c c' ≤ r / 32 := dist_dev_le (by linarith) fun t ht => by
      rw [hc' t ht]
      exact hd t ht
    have k2 := h.dist_ends (c := c) (c' := c') (by linarith)
    rw [e1] at k2
    exact k2.symm

/-- The product of two numbers in `[0,1]`. -/
def scale (s t : I) : I :=
  ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1, mul_le_one₀ s.2.2 t.2.1 t.2.2⟩

theorem continuous_scale : Continuous fun z : I × I => scale z.1 z.2 := by
  have k : Continuous fun z : I × I => (z.1 : ℝ) * (z.2 : ℝ) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  exact k.subtype_mk _

theorem continuous_scale_right (s : I) : Continuous (scale s) := by
  have k : Continuous fun t : I => ((s, t) : I × I) := by fun_prop
  exact continuous_scale.comp k

/-- `Dev y₀` is contractible: pull each local geodesic back to `y₀` along itself. -/
theorem contractible_dev (y₀ : Y) : ContractibleSpace (Dev y₀) := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨F, hF⟩ : ∃ F : I × Dev y₀ → C(I, Y), ∀ z t, F z t = z.2.1 (scale z.1 t) :=
    ⟨fun z => ⟨fun t => z.2.1 (scale z.1 t),
      z.2.1.continuous.comp (continuous_scale_right z.1)⟩,
      fun _ _ => rfl⟩
  have m0 : ∀ t, scale 0 t = 0 := fun t => Subtype.ext (zero_mul (t : ℝ))
  have m1 : ∀ t, scale 1 t = t := fun t => Subtype.ext (one_mul (t : ℝ))
  have m2 : ∀ s, scale s 0 = 0 := fun s => Subtype.ext (mul_zero (s : ℝ))
  have cF : Continuous F := by
    refine ContinuousMap.continuous_of_continuous_uncurry F ?_
    have e : (Function.uncurry fun x y => F x y) =
        fun w : (I × Dev y₀) × I => w.1.2.1 (scale w.1.1 w.2) := by
      funext w
      exact hF w.1 w.2
    have k1 : Continuous fun w : (I × Dev y₀) × I => (w.1.2.1 : C(I, Y)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have k2 : Continuous fun w : (I × Dev y₀) × I => ((w.1.1, w.2) : I × I) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have k3 : Continuous fun w : (I × Dev y₀) × I => scale w.1.1 w.2 := continuous_scale.comp k2
    rw [e]
    exact k1.eval k3
  have mem : ∀ z, F z 0 = y₀ ∧ ∃ L, LG (fun t => F z (projIcc 0 1 zero_le_one t)) L := by
    intro z
    refine ⟨?_, ?_⟩
    · rw [hF, m2]
      exact z.2.2.1
    · obtain ⟨L, hL⟩ := dfn_LG z.2
      have k := hL.reparam le_rfl z.1.2.1 z.1.2.2
      refine ⟨_, k.congr fun u hu => ?_⟩
      have m : 0 + u * ((z.1 : ℝ) - 0) ∈ Icc (0 : ℝ) 1 := by
        rw [zero_add, sub_zero]
        exact ⟨mul_nonneg hu.1 z.1.2.1, mul_le_one₀ hu.2 z.1.2.1 z.1.2.2⟩
      change dfn z.2 (0 + u * ((z.1 : ℝ) - 0)) = F z (projIcc 0 1 zero_le_one u)
      rw [dfn_of_mem _ m, hF, projIcc_of_mem zero_le_one hu]
      refine congrArg (fun q : I => z.2.1 q) (Subtype.ext ?_)
      change 0 + u * ((z.1 : ℝ) - 0) = (z.1 : ℝ) * u
      ring
  have c0 : (ContinuousMap.const I y₀) 0 = y₀ ∧
      ∃ L, LG (fun t => (ContinuousMap.const I y₀) (projIcc 0 1 zero_le_one t)) L :=
    ⟨rfl, 0, LG.const y₀⟩
  refine ⟨⟨ContinuousMap.const I y₀, c0⟩, ContinuousMap.Homotopic.symm
    ⟨⟨⟨fun z => ⟨F z, mem z⟩, cF.subtype_mk _⟩, fun c => ?_, fun c => ?_⟩⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change F (0, c) t = y₀
    rw [hF]
    change c.1 (scale 0 t) = y₀
    rw [m0]
    exact c.2.1
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change F (1, c) t = c.1 t
    rw [hF]
    change c.1 (scale 1 t) = c.1 t
    rw [m1]

theorem simplyConnected_dev (y₀ : Y) : SimplyConnectedSpace (Dev y₀) := by
  haveI := contractible_dev y₀
  infer_instance

instance (y₀ : Y) : Nonempty (Dev y₀) := by
  obtain ⟨c, -⟩ := exists_dev (LG.const y₀) (rfl : (fun _ : ℝ => y₀) 0 = y₀)
  exact ⟨c⟩

/-- In a complete connected space any two points are joined by a local geodesic. -/
theorem Loc.exists_LG [CompleteSpace Y] [PreconnectedSpace Y] (h : Loc Y r) (z x : Y) :
    ∃ (f : ℝ → Y) (L : ℝ), LG f L ∧ f 0 = z ∧ f 1 = x := by
  obtain ⟨c, hc⟩ := (h.lifts z).surjective x
  obtain ⟨L, hL⟩ := dfn_LG c
  exact ⟨dfn c, L, hL, dfn_zero c, hc⟩

/-- In a simply connected complete space there is only one such local geodesic. -/
theorem Loc.unique_LG [CompleteSpace Y] [SimplyConnectedSpace Y] (h : Loc Y r) {f g : ℝ → Y}
    {L L' : ℝ} (hf : LG f L) (hg : LG g L') (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = g t := by
  haveI := simplyConnected_dev (f 0)
  obtain ⟨c, hc⟩ := exists_dev hf rfl
  obtain ⟨c', hc'⟩ := exists_dev hg h0.symm
  have m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : c = c' := injective_of_simplyConnected (h.lifts (f 0)).isCoveringMap
    (((hc 1 m).trans h1).trans (hc' 1 m).symm)
  intro t ht
  rw [← hc t ht, e, hc' t ht]

end SmoothCAT
