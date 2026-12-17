import GroupApproximation.SmoothCAT.Tangent

/-!
# Riemannian manifolds have Euclidean tangent spaces

`HasEuclideanTangent b` of the file `Tangent.lean` is a statement about distances: near `b` the
space is almost isometric to a Euclidean space, with an error that is small compared with the
distance from `b`. Here it is proved for every point of a manifold without boundary whose distance
comes from a continuous Riemannian metric (`hasEuclideanTangent`). No curvature is involved and no
geodesics are used.

The two halves are `exists_dist_le` (a segment in a chart gives a short path in the manifold) and
`exists_le_dist` (a short path in the manifold stays near `b`, so its image in the chart is short).
Both follow the proofs of the two inclusions between the topologies in Mathlib's file
`Geometry/Manifold/Riemannian/Basic.lean`, with constants close to `1`.
-/

open Bundle Set MeasureTheory Manifold Filter Metric
open scoped ENNReal NNReal ContDiff Topology

namespace SmoothCAT

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*}

/-- The derivative of the segment from `x` to `y`. -/
theorem fderiv_lineMap_one (x y : E) (t : ℝ) :
    fderiv ℝ (ContinuousAffineMap.lineMap (R := ℝ) x y) t 1 = y - x := by simp

section Chart

variable [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- A vector of the model space as a tangent vector at `b`, by means of the chart at `b`. If `M`
has a Riemannian metric, then the norm on the right is the one of this metric. -/
def toTangent (b : M) : E →L[ℝ] TangentSpace I b := ContinuousLinearMap.id ℝ E

/-- The chart at `b` as a map to the tangent space at `b`, with value `0` at `b`. -/
def tangentChart (b y : M) : TangentSpace I b :=
  toTangent I b (extChartAt I b y - extChartAt I b b)

theorem tangentChart_sub (b u v : M) : tangentChart I b u - tangentChart I b v =
    toTangent I b (extChartAt I b u - extChartAt I b v) := by
  unfold tangentChart
  rw [← map_sub, sub_sub_sub_cancel_right]

end Chart

section Estimates

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
/-- Near `b` the derivative of the chart at `b` increases norms at most by a factor close to `1`. -/
theorem eventually_chart_le (b : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 b, ∀ v : TangentSpace I y,
      ‖toTangent I b (mfderiv I 𝓘(ℝ, E) (extChartAt I b) y v)‖ ≤ r * ‖v‖ := by
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E
    (fun x : M => TangentSpace I x) b hr, chart_source_mem_nhds H b] with y hy h'y v
  have k := (((trivializationAt E (fun x : M => TangentSpace I x) b).symmL ℝ b) ∘L
    ((trivializationAt E (fun x : M => TangentSpace I x) b).continuousLinearMapAt ℝ y)).le_of_opNorm_le
      hy.le v
  rw [ContinuousLinearMap.comp_apply, TangentBundle.continuousLinearMapAt_trivializationAt h'y,
    TangentBundle.symmL_trivializationAt (mem_chart_source H b),
    mfderivWithin_range_extChartAt_symm] at k
  exact k

set_option backward.isDefEq.respectTransparency false in
/-- Near `b` the derivative of the inverse of the chart at `b` increases norms at most by a factor
close to `1`. -/
theorem eventually_symm_le (b : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ z in 𝓝[range I] (extChartAt I b b), ∀ w : E,
      ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I b).symm (range I) z w‖ ≤ r * ‖toTangent I b w‖ := by
  have k : ∀ᶠ y in 𝓝 b, ∀ w : E,
      ‖(trivializationAt E (fun x : M => TangentSpace I x) b).symmL ℝ y w‖ ≤
        r * ‖toTangent I b w‖ := by
    filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt E
      (fun x : M => TangentSpace I x) b hr] with y hy w
    have k := (((trivializationAt E (fun x : M => TangentSpace I x) b).symmL ℝ y) ∘L
      ((trivializationAt E (fun x : M => TangentSpace I x) b).continuousLinearMapAt ℝ
        b)).le_of_opNorm_le hy.le (toTangent I b w)
    rw [ContinuousLinearMap.comp_apply,
      TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H b),
      mfderiv_extChartAt_self] at k
    exact k
  have c : Tendsto (extChartAt I b).symm (𝓝 (extChartAt I b b)) (𝓝 b) := by
    have c := continuousAt_extChartAt_symm (I := I) b
    unfold ContinuousAt at c
    rwa [extChartAt_to_inv] at c
  filter_upwards [nhdsWithin_le_nhds (c.eventually k), extChartAt_target_mem_nhdsWithin b]
    with z hz h'z w
  have hs : (extChartAt I b).symm z ∈ (chartAt H b).source := by
    rw [← extChartAt_source I b]
    exact (extChartAt I b).map_target h'z
  have e := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := I) hs
  rw [(extChartAt I b).right_inv h'z] at e
  have k2 := hz w
  rw [e] at k2
  exact k2

end Estimates

section Distances

variable [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsManifold I 1 M] in
theorem riemannianEDist_eq (u v : M) : riemannianEDist I u v = ENNReal.ofReal (dist u v) := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist]

set_option backward.isDefEq.respectTransparency false in
/-- Near `b` distances in the manifold are at most slightly larger than distances in the chart. -/
theorem exists_dist_le (b : M) {r : ℝ} (hr : 1 < r) :
    ∃ δ > 0, ∀ u v : M, dist b u < δ → dist b v < δ →
      dist u v ≤ r * ‖tangentChart I b u - tangentChart I b v‖ := by
  obtain ⟨ρ, ρpos, hρ⟩ := mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := I) b) (eventually_symm_le I b hr))
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((continuousAt_extChartAt (I := I) b).preimage_mem_nhds (ball_mem_nhds _ ρpos))
      (chart_source_mem_nhds H b))
  refine ⟨δ, δpos, fun u v hu hv => ?_⟩
  obtain ⟨hu1, hu2⟩ := hδ (mem_ball'.2 hu)
  obtain ⟨hv1, hv2⟩ := hδ (mem_ball'.2 hv)
  have hu3 : u ∈ (extChartAt I b).source := by rw [extChartAt_source]; exact hu2
  have hv3 : v ∈ (extChartAt I b).source := by rw [extChartAt_source]; exact hv2
  have hu4 := extChartAt_target_subset_range (I := I) b ((extChartAt I b).map_source hu3)
  have hv4 := extChartAt_target_subset_range (I := I) b ((extChartAt I b).map_source hv3)
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I b u) (extChartAt I b v)
  have η0 : η 0 = extChartAt I b u := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  have η1 : η 1 = extChartAt I b v := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  let γ : ℝ → M := (extChartAt I b).symm ∘ η
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ (extChartAt I b).target ∧ ∀ w : E,
      ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I b).symm (range I) (η t) w‖ ≤
        r * ‖toTangent I b w‖ := by
    intro t ht
    have m : η t ∈ segment ℝ (extChartAt I b u) (extChartAt I b v) := by
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, by simp [η, ContinuousAffineMap.coe_lineMap_eq]⟩
    exact hρ (((convex_ball _ _).inter I.convex_range).segment_subset ⟨hu1, hu4⟩ ⟨hv1, hv4⟩ m)
  have ηs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (ContinuousAffineMap.contDiff _).contDiffOn
  have len : riemannianEDist I u v ≤ pathELength I γ 0 1 := by
    refine riemannianEDist_le_pathELength
      ((contMDiffOn_extChartAt_symm b).comp ηs fun t ht => (hη t ht).1) ?_ ?_ zero_le_one
    · show (extChartAt I b).symm (η 0) = u
      rw [η0]
      exact (extChartAt I b).left_inv hu3
    · show (extChartAt I b).symm (η 1) = v
      rw [η1]
      exact (extChartAt I b).left_inv hv3
  have nrm : ‖toTangent I b (extChartAt I b v - extChartAt I b u)‖ =
      ‖tangentChart I b u - tangentChart I b v‖ := by
    rw [← tangentChart_sub, norm_sub_rev]
  have bound : pathELength I γ 0 1 ≤
      ENNReal.ofReal (r * ‖tangentChart I b u - tangentChart I b v‖) := by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    have each : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1‖ₑ ≤
        ENNReal.ofReal (r * ‖tangentChart I b u - tangentChart I b v‖) := by
      intro t ht
      have ud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
      have d1 : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t =
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I b).symm (range I) (η t)) ∘L
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) := by
        apply mfderivWithin_comp
        · exact mdifferentiableWithinAt_extChartAt_symm (hη t ht).1
        · exact ηs.mdifferentiableOn one_ne_zero t ht
        · exact fun s hs => extChartAt_target_subset_range (I := I) b (hη s hs).1
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact ud
      have d2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t (1 : ℝ) =
          extChartAt I b v - extChartAt I b u := by
        rw [mfderivWithin_eq_fderivWithin,
          fderivWithin_eq_fderiv ud (ContinuousAffineMap.differentiableAt _)]
        exact fderiv_lineMap_one (E := E) (extChartAt I b u) (extChartAt I b v) t
      have d3 : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1 =
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I b).symm (range I) (η t))
            (extChartAt I b v - extChartAt I b u) := by
        rw [← d2]
        exact congr($d1 1)
      rw [d3, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((hη t ht).2 _).trans_eq (congrArg (r * ·) nrm))
    refine (setLIntegral_mono' measurableSet_Icc each).trans_eq ?_
    simp
  have k := len.trans bound
  rw [riemannianEDist_eq] at k
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (norm_nonneg _))).1 k

set_option backward.isDefEq.respectTransparency false in
/-- Near `b` distances in the chart are at most slightly larger than distances in the manifold. -/
theorem exists_le_dist [FiniteDimensional ℝ E] (b : M) {r : ℝ} (hr : 1 < r) :
    ∃ δ > 0, ∀ u v : M, dist b u < δ → dist b v < δ →
      ‖tangentChart I b u - tangentChart I b v‖ ≤ r * dist u v := by
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℝ, 1 < s ∧ s * s = r :=
    ⟨√r, (Real.lt_sqrt zero_le_one).2 (by rwa [one_pow]), Real.mul_self_sqrt (by linarith)⟩
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.1
    (inter_mem (eventually_chart_le I b hs) (chart_source_mem_nhds H b))
  have hs2 : 0 < 1 + 2 * s := by linarith
  refine ⟨δ / (1 + 2 * s), div_pos δpos hs2, fun u v hu hv => ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · simp
  have d0 : 0 < dist u v := dist_pos.2 huv
  have d1 : dist u v ≤ dist b u + dist b v := by
    have := dist_triangle u b v
    rwa [dist_comm u b] at this
  have lt : riemannianEDist I u v < ENNReal.ofReal (s * dist u v) := by
    rw [riemannianEDist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) d0)).2 (by nlinarith)
  obtain ⟨γ, g0, g1, gs, gl⟩ := exists_lt_of_riemannianEDist_lt lt
  have inside : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball b δ := by
    intro t ht
    have e1 : riemannianEDist I u (γ t) ≤ pathELength I γ 0 t :=
      riemannianEDist_le_pathELength (gs.mono (Icc_subset_Icc le_rfl ht.2)) g0 rfl ht.1
    have e2 : pathELength I γ 0 t ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht.2
    have e3 : dist u (γ t) < s * dist u v := by
      have k := (e1.trans e2).trans_lt gl
      rw [riemannianEDist_eq] at k
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) d0)).1 k
    rw [mem_ball']
    have e4 := dist_triangle b u (γ t)
    have e5 : δ / (1 + 2 * s) * (1 + 2 * s) = δ := div_mul_cancel₀ _ hs2.ne'
    have e6 : s * dist u v ≤ s * (2 * (δ / (1 + 2 * s))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have src : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt H b).source := fun t ht => (hδ (inside t ht)).2
  let f : ℝ → TangentSpace I b := fun t => toTangent I b (extChartAt I b (γ t))
  have D : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
      (toTangent I b (mfderiv I 𝓘(ℝ, E) (extChartAt I b) (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1))) (Icc 0 1) t := by
    intro t ht
    have a1 := (gs.mdifferentiableOn one_ne_zero t ht).hasMFDerivWithinAt
    have a2 := (mdifferentiableAt_extChartAt (I := I) (src t ht)).hasMFDerivAt
    have a3 := (a2.comp_hasMFDerivWithinAt t a1).hasFDerivWithinAt
    exact ((toTangent I b).hasFDerivAt.comp_hasFDerivWithinAt t a3).hasDerivWithinAt
  have fs : ContDiffOn ℝ 1 f (Icc 0 1) :=
    (toTangent I b).contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp gs src))
  have k := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc fs zero_le_one
  have k2 : ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin f (Icc 0 1) t‖ₑ ≤
      ENNReal.ofReal s * pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [(D t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), ← ofReal_norm,
      ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal ((hδ (inside t ht)).1 _)
  have k3 : ENNReal.ofReal ‖f 1 - f 0‖ ≤ ENNReal.ofReal (r * dist u v) := by
    rw [ofReal_norm]
    refine (k.trans k2).trans ((mul_le_mul_right gl.le _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by linarith), ← mul_assoc, hsr]
  have k4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) d0.le)).1 k3
  have k5 : tangentChart I b v - tangentChart I b u = f 1 - f 0 := by
    show _ = toTangent I b (extChartAt I b (γ 1)) - toTangent I b (extChartAt I b (γ 0))
    rw [tangentChart_sub, g0, g1, map_sub]
  rw [norm_sub_rev, k5]
  exact k4

set_option backward.isDefEq.respectTransparency false in
/-- **A Riemannian manifold has a Euclidean tangent space at each point**, as a metric space. -/
theorem hasEuclideanTangent [FiniteDimensional ℝ E] [I.Boundaryless] (b : M) :
    HasEuclideanTangent b := by
  refine ⟨TangentSpace I b, inferInstance, inferInstance,
    (inferInstance : FiniteDimensional ℝ E), tangentChart I b, ?_, ?_, ?_⟩
  · unfold tangentChart
    rw [sub_self, map_zero]
  · intro ε hε
    obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r : ℝ, 1 < r ∧ r - 1 ≤ ε / 4 ∧ r ≤ 2 :=
      ⟨1 + min (ε / 4) 1, by have : 0 < min (ε / 4) 1 := lt_min (by linarith) one_pos
                             linarith,
        by linarith [min_le_left (ε / 4) 1], by linarith [min_le_right (ε / 4) 1]⟩
    obtain ⟨δ₁, h1, H1⟩ := exists_dist_le I b hr1
    obtain ⟨δ₂, h2, H2⟩ := exists_le_dist I b hr1
    refine ⟨min δ₁ δ₂, lt_min h1 h2, fun u v hu hv => ?_⟩
    have a1 := H1 u v (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
    have a2 := H2 u v (hu.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _))
    have a3 : dist u v ≤ 2 * max (dist b u) (dist b v) := by
      have := dist_triangle u b v
      rw [dist_comm u b] at this
      linarith [le_max_left (dist b u) (dist b v), le_max_right (dist b u) (dist b v)]
    have d0 : 0 ≤ dist u v := dist_nonneg
    have n0 := norm_nonneg (tangentChart I b u - tangentChart I b v)
    have a4 : ‖tangentChart I b u - tangentChart I b v‖ ≤ 2 * dist u v :=
      a2.trans (mul_le_mul_of_nonneg_right hr3 d0)
    have a5 := mul_le_mul_of_nonneg_right hr2 d0
    have a6 := mul_le_mul_of_nonneg_right hr2 n0
    have a7 : ε / 4 * dist u v ≤ ε / 4 * (2 * max (dist b u) (dist b v)) :=
      mul_le_mul_of_nonneg_left a3 (by linarith)
    have a8 : ε / 4 * ‖tangentChart I b u - tangentChart I b v‖ ≤ ε / 4 * (2 * dist u v) :=
      mul_le_mul_of_nonneg_left a4 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  · intro v
    obtain ⟨e, he⟩ : ∃ e : E, toTangent I b e = v := ⟨v, rfl⟩
    have nv := norm_nonneg v
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, 1 < r ∧ r * ‖v‖ ≤ ‖v‖ + 1 := by
      refine ⟨1 + 1 / (‖v‖ + 1), by linarith [one_div_pos.2 (by linarith : 0 < ‖v‖ + 1)], ?_⟩
      have : 1 / (‖v‖ + 1) * ‖v‖ ≤ 1 := by
        rw [one_div, ← div_eq_inv_mul, div_le_one (by linarith)]
        linarith
      linarith
    obtain ⟨δ, δpos, hδ⟩ := exists_dist_le I b hr1
    have p : Tendsto (fun s : ℝ => extChartAt I b b + s • e) (𝓝[>] 0) (𝓝 (extChartAt I b b)) := by
      have c : Continuous fun s : ℝ => extChartAt I b b + s • e := by fun_prop
      have c0 := c.tendsto 0
      rw [zero_smul, add_zero] at c0
      exact c0.mono_left nhdsWithin_le_nhds
    have c : Tendsto (extChartAt I b).symm (𝓝 (extChartAt I b b)) (𝓝 b) := by
      have c := continuousAt_extChartAt_symm (I := I) b
      unfold ContinuousAt at c
      rwa [extChartAt_to_inv] at c
    have good : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧
        tangentChart I b ((extChartAt I b).symm (extChartAt I b b + s • e)) = s • v ∧
        dist b ((extChartAt I b).symm (extChartAt I b b + s • e)) < δ := by
      filter_upwards [self_mem_nhdsWithin, p.eventually (extChartAt_target_mem_nhds (I := I) b),
        (c.comp p).eventually (ball_mem_nhds b δpos)] with s s1 s2 s3
      refine ⟨s1, ?_, mem_ball'.1 s3⟩
      unfold tangentChart
      rw [(extChartAt I b).right_inv s2, add_sub_cancel_left, map_smul, he]
    refine ⟨fun s => (extChartAt I b).symm (extChartAt I b b + s • e), ?_, ?_⟩
    · filter_upwards [good] with s hs
      have k := hδ b _ (by rw [dist_self]; exact δpos) hs.2.2
      have z : tangentChart I b b = 0 := by
        unfold tangentChart
        rw [sub_self, map_zero]
      rw [hs.2.1, z, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at k
      nlinarith [mul_le_mul_of_nonneg_left hr2 hs.1.le]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [good] with s hs
      rw [hs.2.1, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]

end Distances

end

end SmoothCAT
