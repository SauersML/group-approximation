import GroupApproximation.SmoothCAT.Parts

/-!
# The universal cover of a manifold of nonpositive curvature is a Hadamard space

`hadamardCover_of_locallyHadamard` proves PART 10 of `Parts.lean`, `HadamardCover`, from its two
halves `LocallyHadamard` (PART 10A) and `CartanHadamardZero` (PART 10B).

By PART 10A the manifold `M` is homeomorphic to a geodesic space `N` whose small balls are Hadamard
spaces. By PART 10B this space has a covering `q : Y → N` with `Y` a complete Hadamard space, and
`q` preserves distances near each point. Let `cov : X → M` be any covering with `X` simply
connected. Three steps remain:

* `exists_homeomorph_over`: two simply connected coverings of the same space are homeomorphic over
  this space. So `X` is homeomorphic to `Y` over `N`.
* `HasEuclideanTangent.of_covering`: the tangent spaces of `Y` are those of `N`.
* `isometry_of_comp_eq`: a homeomorphism of `Y` over `N` is an isometry. It preserves distances near
  each point, and in a complete space with midpoints this is enough
  (`dist_le_of_locally_isometric`): otherwise there are two points whose distance grows, then two
  such points at half the distance, and so on, and near the limit of these pairs there is a
  contradiction.
-/

open Filter Topology
open scoped Manifold ContDiff

namespace SmoothCAT

/-! ### Simply connected coverings -/

/-- Two coverings of `B` by simply connected and locally path connected spaces are homeomorphic
over `B`. -/
theorem exists_homeomorph_over {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace B] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E'] {p : E → B} {q : E' → B}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) {a : E} {a' : E'} (h : p a = q a') :
    ∃ φ : E ≃ₜ E', ∀ x, q (φ x) = p x := by
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ a a' h.symm
  obtain ⟨G, ⟨G0, hG⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ a' a h
  have hF' : ∀ x, q (F x) = p x := fun x => congrFun hF x
  have hG' : ∀ y, p (G y) = q y := fun y => congrFun hG y
  have c1 : Continuous fun x => G (F x) := G.continuous.comp F.continuous
  have c2 : Continuous fun y => F (G y) := F.continuous.comp G.continuous
  have i1 : Continuous fun x : E => x := continuous_id
  have i2 : Continuous fun y : E' => y := continuous_id
  have e1 : (p ∘ fun x => G (F x)) = p ∘ fun x => x :=
    funext fun x => (hG' (F x)).trans (hF' x)
  have e2 : (q ∘ fun y => F (G y)) = q ∘ fun y => y :=
    funext fun y => (hF' (G y)).trans (hG' y)
  have s1 : G (F a) = a := by rw [F0, G0]
  have s2 : F (G a') = a' := by rw [G0, F0]
  have GF : (fun x => G (F x)) = fun x => x := hp.eq_of_comp_eq c1 i1 e1 a s1
  have FG : (fun y => F (G y)) = fun y => y := hq.eq_of_comp_eq c2 i2 e2 a' s2
  exact ⟨{ toFun := F
           invFun := G
           left_inv := fun x => congrFun GF x
           right_inv := fun y => congrFun FG y
           continuous_toFun := F.continuous
           continuous_invFun := G.continuous }, hF'⟩

/-! ### Maps that preserve distances near each point -/

/-- Let `Y` be a complete space with midpoints. If `f` preserves distances near each point of `Y`,
then `f` does not increase any distance. -/
theorem dist_le_of_locally_isometric {Y Z : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MetricSpace Z]
    (mid : ∀ x y : Y, ∃ c, dist x c = 1 / 2 * dist x y ∧ dist c y = 1 / 2 * dist x y)
    {f : Y → Z} (hf : ∀ x : Y, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      dist (f y) (f z) = dist y z) (x y : Y) : dist (f x) (f y) ≤ dist x y := by
  by_contra hbad
  rw [not_le] at hbad
  -- one of the two halves of a bad pair is bad
  have step : ∀ p : Y × Y, ∃ q : Y × Y, dist p.1 p.2 < dist (f p.1) (f p.2) →
      dist q.1 q.2 < dist (f q.1) (f q.2) ∧ dist q.1 q.2 = 1 / 2 * dist p.1 p.2 ∧
        dist p.1 q.1 ≤ 1 / 2 * dist p.1 p.2 := by
    rintro ⟨a, b⟩
    obtain ⟨c, h1, h2⟩ := mid a b
    by_cases k : dist a c < dist (f a) (f c)
    · refine ⟨(a, c), fun _ => ⟨k, h1, ?_⟩⟩
      show dist a a ≤ 1 / 2 * dist a b
      rw [dist_self]
      exact mul_nonneg (by norm_num) dist_nonneg
    · refine ⟨(c, b), fun h => ⟨?_, h2, h1.le⟩⟩
      show dist c b < dist (f c) (f b)
      have h' : dist a b < dist (f a) (f b) := h
      have t := dist_triangle (f a) (f c) (f b)
      by_contra k3
      rw [not_lt] at k k3
      linarith
  choose g hg using step
  obtain ⟨u, u0, us⟩ : ∃ u : ℕ → Y × Y, u 0 = (x, y) ∧ ∀ n, u (n + 1) = g (u n) :=
    ⟨fun n => g^[n] (x, y), rfl, fun n => Function.iterate_succ_apply' g n (x, y)⟩
  have bad : ∀ n, dist (u n).1 (u n).2 < dist (f (u n).1) (f (u n).2) := by
    intro n
    induction n with
    | zero =>
      rw [u0]
      exact hbad
    | succ n ih =>
      rw [us]
      exact (hg (u n) ih).1
  have len : ∀ n, dist (u n).1 (u n).2 = dist x y / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [u0]
    | succ n ih =>
      rw [us, (hg (u n) (bad n)).2.1, ih, pow_succ]
      ring
  have cau : CauchySeq fun n => (u n).1 := by
    refine cauchySeq_of_le_geometric_two (C := dist x y) fun n => ?_
    have k := (hg (u n) (bad n)).2.2
    rw [len n] at k
    show dist (u n).1 (u (n + 1)).1 ≤ dist x y / 2 / 2 ^ n
    rw [us]
    refine k.trans_eq ?_
    ring
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete cau
  obtain ⟨r, r0, hr⟩ := hf l
  have d0 : Tendsto (fun n : ℕ => dist x y / 2 ^ n) atTop (𝓝 0) := by
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (dist x y)
    rw [mul_zero] at t
    refine t.congr fun n => ?_
    show dist x y * (1 / 2) ^ n = dist x y / 2 ^ n
    rw [one_div, inv_pow, div_eq_mul_inv]
  have e1 : ∀ᶠ n in atTop, dist (u n).1 l < r / 2 :=
    Metric.tendsto_nhds.1 hl (r / 2) (half_pos r0)
  have e2 : ∀ᶠ n : ℕ in atTop, dist x y / 2 ^ n < r / 2 := d0.eventually_lt_const (half_pos r0)
  obtain ⟨n, n1, n2⟩ := (e1.and e2).exists
  have m1 : (u n).1 ∈ Metric.ball l r := by
    rw [Metric.mem_ball]
    linarith
  have m2 : (u n).2 ∈ Metric.ball l r := by
    rw [Metric.mem_ball]
    have t := dist_triangle (u n).2 (u n).1 l
    rw [dist_comm (u n).2 (u n).1, len n] at t
    linarith
  exact absurd (hr _ m1 _ m2) (bad n).ne'

/-- If `q` preserves distances near each point and `q ∘ g = q`, then `g` preserves distances near
each point. -/
theorem locally_isometric_of_comp_eq {Y N : Type*} [MetricSpace Y] [MetricSpace N] {q : Y → N}
    (hq : ∀ x : Y, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      dist (q y) (q z) = dist y z) {g : Y → Y} (hg : Continuous g) (h : ∀ x, q (g x) = q x)
    (x : Y) : ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      dist (g y) (g z) = dist y z := by
  obtain ⟨r₁, h₁, k₁⟩ := hq x
  obtain ⟨r₂, h₂, k₂⟩ := hq (g x)
  have cx : ContinuousAt g x := hg.continuousAt
  obtain ⟨δ, hδ, kδ⟩ := Metric.continuousAt_iff.1 cx r₂ h₂
  refine ⟨min r₁ δ, lt_min h₁ hδ, fun y hy z hz => ?_⟩
  rw [Metric.mem_ball, lt_min_iff] at hy hz
  have a1 := k₂ (g y) (Metric.mem_ball.2 (kδ hy.2)) (g z) (Metric.mem_ball.2 (kδ hz.2))
  have a2 := k₁ y (Metric.mem_ball.2 hy.1) z (Metric.mem_ball.2 hz.1)
  rw [h y, h z] at a1
  exact a1.symm.trans a2

/-- Let `Y` be a complete space with midpoints, and let `q` be a map on `Y` that preserves distances
near each point. Every homeomorphism `g` of `Y` with `q ∘ g = q` is an isometry. -/
theorem isometry_of_comp_eq {Y N : Type*} [MetricSpace Y] [CompleteSpace Y] [MetricSpace N]
    (mid : ∀ x y : Y, ∃ c, dist x c = 1 / 2 * dist x y ∧ dist c y = 1 / 2 * dist x y)
    {q : Y → N} (hq : ∀ x : Y, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      dist (q y) (q z) = dist y z) (g : Y ≃ₜ Y) (h : ∀ x, q (g x) = q x) : Isometry g := by
  have h' : ∀ x, q (g.symm x) = q x := fun x => by
    have k := h (g.symm x)
    rw [g.apply_symm_apply] at k
    exact k.symm
  refine Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_
  · exact dist_le_of_locally_isometric mid (locally_isometric_of_comp_eq hq g.continuous h) x y
  · have k := dist_le_of_locally_isometric mid
      (locally_isometric_of_comp_eq hq g.symm.continuous h') (g x) (g y)
    rw [g.symm_apply_apply, g.symm_apply_apply] at k
    exact k

/-! ### Tangent spaces -/

/-- If the covering `q` preserves distances near each point, then `Y` has a Euclidean tangent space
at `b` when the base has one at `q b`. -/
theorem HasEuclideanTangent.of_covering {Y N : Type*} [MetricSpace Y] [MetricSpace N] {q : Y → N}
    (hc : IsCoveringMap q) (hq : ∀ x : Y, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      dist (q y) (q z) = dist y z) {b : Y} (h : HasEuclideanTangent (q b)) :
    HasEuclideanTangent b := by
  obtain ⟨V, i1, i2, i3, φ, hφ⟩ := h
  obtain ⟨r, r0, hr⟩ := hq b
  have hb : b ∈ Metric.ball b r := Metric.mem_ball_self r0
  -- an inverse `σ` of `q` near `q b`
  have inv : ∀ y : N, ∃ x : Y, y ∈ q '' Metric.ball b r → x ∈ Metric.ball b r ∧ q x = y := by
    intro y
    by_cases hy : y ∈ q '' Metric.ball b r
    · obtain ⟨x, hx, e⟩ := hy
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨b, fun k => absurd k hy⟩
  choose σ hσ using inv
  obtain ⟨ρ, ρ0, hρ⟩ :=
    Metric.mem_nhds_iff.1 (hc.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds b r0))
  refine ⟨V, i1, i2, i3, fun y => φ (q y), ⟨hφ.map_base, fun ε hε => ?_, fun v => ?_⟩⟩
  · obtain ⟨δ, δ0, H⟩ := hφ.almost_isometric ε hε
    refine ⟨min δ r, lt_min δ0 r0, fun u v hu hv => ?_⟩
    rw [lt_min_iff] at hu hv
    have mu : u ∈ Metric.ball b r := Metric.mem_ball'.2 hu.2
    have mv : v ∈ Metric.ball b r := Metric.mem_ball'.2 hv.2
    have du := hr b hb u mu
    have dv := hr b hb v mv
    have k := H (q u) (q v) (by rw [du]; exact hu.1) (by rw [dv]; exact hv.1)
    rw [du, dv, hr u mu v mv] at k
    exact k
  · obtain ⟨c, c1, c2⟩ := hφ.onto v
    have near : ∀ᶠ s in 𝓝[>] (0 : ℝ), (‖v‖ + 1) * s < ρ := by
      have ct : Continuous fun s : ℝ => (‖v‖ + 1) * s := continuous_const.mul continuous_id
      have t : Tendsto (fun s : ℝ => (‖v‖ + 1) * s) (𝓝[>] 0) (𝓝 ((‖v‖ + 1) * 0)) :=
        (ct.tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at t
      exact t.eventually_lt_const ρ0
    have good : ∀ᶠ s in 𝓝[>] (0 : ℝ), σ (c s) ∈ Metric.ball b r ∧ q (σ (c s)) = c s := by
      filter_upwards [c1, near] with s h1 h2
      exact hσ _ (hρ (Metric.mem_ball'.2 (h1.trans_lt h2)))
    refine ⟨fun s => σ (c s), ?_, ?_⟩
    · filter_upwards [c1, good] with s h1 h2
      show dist b (σ (c s)) ≤ (‖v‖ + 1) * s
      rw [← hr b hb _ h2.1, h2.2]
      exact h1
    · refine c2.congr' ?_
      filter_upwards [good] with s h2
      show s⁻¹ • φ (c s) = s⁻¹ • φ (q (σ (c s)))
      rw [h2.2]

/-! ### The theorem -/

/-- **PART 10 from its two halves.** -/
theorem hadamardCover_of_locallyHadamard (h1 : LocallyHadamard) (h2 : CartanHadamardZero) :
    HadamardCover := by
  intro n M _ _ _ _ hM X _ _ cov hcov
  obtain ⟨N, mN, h, hgeo, htan, hball⟩ := h1 n M hM
  obtain ⟨cM, -⟩ := hM
  haveI : CompactSpace N := h.compactSpace
  haveI : ConnectedSpace N := h.surjective.connectedSpace h.continuous
  obtain ⟨Y, mY, q, hq, hY, cY⟩ := h2 N hgeo hball
  haveI : SimplyConnectedSpace Y := hq.simplyConnected
  -- both covering spaces have charts, so they are locally path connected
  haveI : LocallyPathConnectedSpace X := by
    obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) :=
      nonempty_chartedSpace hcov.isLocalHomeomorph
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  haveI : LocallyPathConnectedSpace Y := by
    have k : IsCoveringMap (h.symm ∘ q) := hq.isCoveringMap.homeomorph_comp h.symm
    obtain ⟨cY'⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) Y) :=
      nonempty_chartedSpace k.isLocalHomeomorph
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) Y
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨y₀, hy₀⟩ := hq.surjective (h (cov x₀))
  have hc : IsCoveringMap (h ∘ cov) := hcov.homeomorph_comp h
  have h₀ : (h ∘ cov) x₀ = q y₀ := hy₀.symm
  obtain ⟨φ, hφ⟩ := exists_homeomorph_over hc hq.isCoveringMap h₀
  refine ⟨Y, mY, φ, cY, hY, fun b =>
    HasEuclideanTangent.of_covering hq.isCoveringMap hq.localIsometry (htan (q b)), fun f hf => ?_⟩
  have key : ∀ y, q (φ (f (φ.symm y))) = q y := fun y => by
    have k1 : q (φ (f (φ.symm y))) = h (cov (f (φ.symm y))) := hφ _
    have k2 : cov (f (φ.symm y)) = cov (φ.symm y) := congrFun hf _
    have k3 : q (φ (φ.symm y)) = h (cov (φ.symm y)) := hφ _
    rw [φ.apply_symm_apply] at k3
    rw [k1, k2, k3]
  have fin := isometry_of_comp_eq (fun x y => hY.exists_isMid x y) hq.localIsometry
    ((φ.symm.trans f).trans φ) key
  exact fin

end SmoothCAT
