import GroupApproximation.SmoothCAT.RiemannianTangent
import GroupApproximation.SmoothCAT.ChartOfMetric
import GroupApproximation.SmoothCAT.LocalHadamard

/-!
# Exponential maps of a manifold of nonpositive curvature do not shrink distances

`IsChartExp` (file `ChartGeodesic`) gives an exponential map in the chart at `p`, which does not
shrink the lengths of vectors. Here these facts are carried to the manifold and its distance:

* `norm_frame_sub_lt`: a path from `exp_x v` to `exp_x w` that stays near `p` is at least as long as
  `‖v - w‖`. For its image under the inverse of `exp_x` is a path from `v` to `w` which is not
  longer.
* `dist_exp_le`: rays from `0` go to paths of constant speed.
* `exists_hasExpMaps`: so the exponential maps have the properties `HasExpMaps`.

The conclusion is drawn in the file `SmallBalls`.
-/

open Bundle Set MeasureTheory Manifold Metric
open scoped ENNReal NNReal ContDiff Topology

namespace SmoothCAT

/-- The image of a path under a linear map is at least as long as the distance of its ends. -/
theorem enorm_clm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {η : ℝ → E}
    (hη : ContDiffOn ℝ 1 η (Icc 0 1)) {φ : ℝ → ℝ≥0∞}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖L (derivWithin η (Icc 0 1) t)‖ₑ ≤ φ t) :
    ‖L (η 1) - L (η 0)‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, φ t := by
  have k := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    (L.contDiff.comp_contDiffOn hη) zero_le_one
  refine k.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
  have d : HasDerivWithinAt (L ∘ η) (L (derivWithin η (Icc 0 1) t)) (Icc 0 1) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hη.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [d.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact h t ht

-- The norms on the tangent spaces come from `RiemannianBundle`; the unifier must see that they
-- induce the topology that the tangent spaces have already.
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x)]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Two points are joined by a path that is not much longer than their distance, and stays near the
first point. -/
theorem exists_short_path [IsRiemannianManifold (𝓡 n) N] {y y' : N} {L : ℝ} (h : dist y y' < L) :
    ∃ σ : ℝ → N, σ 0 = y ∧ σ 1 = y' ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 σ (Icc 0 1) ∧
      pathELength (𝓡 n) σ 0 1 < ENNReal.ofReal L ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist y (σ t) < L := by
  have L0 : 0 < L := dist_nonneg.trans_lt h
  have lt : riemannianEDist (𝓡 n) y y' < ENNReal.ofReal L := by
    rw [riemannianEDist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff L0).2 h
  obtain ⟨σ, g0, g1, gs, gl⟩ := exists_lt_of_riemannianEDist_lt lt
  refine ⟨σ, g0, g1, gs, gl, fun t ht => ?_⟩
  have e1 : riemannianEDist (𝓡 n) y (σ t) ≤ pathELength (𝓡 n) σ 0 t :=
    riemannianEDist_le_pathELength (gs.mono (Icc_subset_Icc le_rfl ht.2)) g0 rfl ht.1
  have e2 : pathELength (𝓡 n) σ 0 t ≤ pathELength (𝓡 n) σ 0 1 := pathELength_mono le_rfl ht.2
  have k := (e1.trans e2).trans_lt gl
  rw [riemannianEDist_eq] at k
  exact (ENNReal.ofReal_lt_ofReal_iff L0).1 k

variable [IsManifold (𝓡 n) ∞ N]

section Norm

variable (p : N) {z : EuclideanSpace ℝ (Fin n)}

variable (g : SmoothMetric (n := n) N)
  (hg : ∀ (x : N) (v w : TangentSpace (𝓡 n) x), inner ℝ v w = g.inner x v w)

include hg

theorem norm_frame_sq (z a : 𝔼) : ‖frame p z a‖ ^ 2 = chartMetric g p z a a :=
  (real_inner_self_eq_norm_sq _).symm.trans (hg _ _ _)

theorem norm_sq_eq_chart {x : N} (hx : x ∈ (extChartAt (𝓡 n) p).source)
    (v : TangentSpace (𝓡 n) x) :
    ‖v‖ ^ 2 = chartMetric g p (extChartAt (𝓡 n) p x)
      (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) x v)
      (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) x v) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt (𝓡 n) p).target, (extChartAt (𝓡 n) p).symm y = x :=
    ⟨_, (extChartAt (𝓡 n) p).map_source hx, (extChartAt (𝓡 n) p).left_inv hx⟩
  obtain ⟨a, rfl⟩ : ∃ a, frame p y a = v := ⟨_, frame_mfderiv_chart p hy v⟩
  have e := mfderiv_chart_frame p hy a
  have r := (extChartAt (𝓡 n) p).right_inv hy
  have k : ∀ (y' b : 𝔼), y' = y → b = a → chartMetric g p y a a = chartMetric g p y' b b := by
    rintro y' b rfl rfl
    rfl
  rw [norm_frame_sq p g hg]
  exact k _ _ r e

theorem norm_frame_le {z z' a b : 𝔼}
    (h : chartMetric g p z a a ≤ chartMetric g p z' b b) : ‖frame p z a‖ ≤ ‖frame p z' b‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_frame_sq p g hg,
    norm_frame_sq p g hg]
  exact h

theorem norm_frame_eq {z z' a b : 𝔼}
    (h : chartMetric g p z a a = chartMetric g p z' b b) : ‖frame p z a‖ = ‖frame p z' b‖ :=
  le_antisymm (norm_frame_le p g hg h.le) (norm_frame_le p g hg h.ge)

end Norm

section Paths

variable (p : N) (g : SmoothMetric (n := n) N)
  (hg : ∀ (x : N) (v w : TangentSpace (𝓡 n) x), inner ℝ v w = g.inner x v w)
  {z₀ : EuclideanSpace ℝ (Fin n)} {ρ δ : ℝ}
  {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  (H : IsChartExp (extChartAt (𝓡 n) p).target (chartMetric g p) z₀ ρ δ e A)

include H in
omit [RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x)] in
theorem exp_mem_target {z : 𝔼} (hz : z ∈ ball z₀ ρ) {a : 𝔼} (ha : a ∈ ball (0 : 𝔼) ρ) :
    e z a ∈ (extChartAt (𝓡 n) p).target := by
  obtain ⟨_, -, hT⟩ := H.geodesic z hz a ha
  have k := (hT 1 ⟨zero_le_one, le_rfl⟩).1
  rwa [one_smul] at k

include H hg in
/-- A path from `exp a` to `exp b` near `p` is at least as long as `‖b - a‖`. -/
theorem enorm_frame_sub_le {z : 𝔼} (hz : z ∈ ball z₀ δ) {a b : 𝔼} (ha : a ∈ ball (0 : 𝔼) ρ)
    (hb : b ∈ ball (0 : 𝔼) ρ) {σ : ℝ → N} (hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 σ (Icc 0 1))
    (h0 : σ 0 = (extChartAt (𝓡 n) p).symm (e z a)) (h1 : σ 1 = (extChartAt (𝓡 n) p).symm (e z b))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ (extChartAt (𝓡 n) p).source ∧
      extChartAt (𝓡 n) p (σ t) ∈ ball z₀ δ) :
    ‖frame p z b - frame p z a‖ₑ ≤ pathELength (𝓡 n) σ 0 1 := by
  obtain ⟨l, lc, hl⟩ := H.inverse z hz
  have hzρ : z ∈ ball z₀ ρ := ball_subset_ball H.δ_le hz
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have src : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ (chartAt 𝔼 p).source := fun t ht => by
    rw [← extChartAt_source (𝓡 n)]
    exact (hin t ht).1
  let c : ℝ → 𝔼 := fun t => extChartAt (𝓡 n) p (σ t)
  have cc : ContDiffOn ℝ 1 c (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp hσ src)
  let η : ℝ → 𝔼 := fun t => l (c t)
  have ηc : ContDiffOn ℝ 1 η (Icc 0 1) := lc.comp cc fun t ht => (hin t ht).2
  have eη : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ ball (0 : 𝔼) ρ ∧ e z (η t) = c t := fun t ht =>
    hl _ (hin t ht).2
  have η0 : η 0 = a := by
    refine H.injOn z hzρ (eη 0 i0).1 ha ?_
    rw [(eη 0 i0).2]
    show extChartAt (𝓡 n) p (σ 0) = e z a
    rw [h0]
    exact (extChartAt (𝓡 n) p).right_inv (exp_mem_target p g H hzρ ha)
  have η1 : η 1 = b := by
    refine H.injOn z hzρ (eη 1 i1).1 hb ?_
    rw [(eη 1 i1).2]
    show extChartAt (𝓡 n) p (σ 1) = e z b
    rw [h1]
    exact (extChartAt (𝓡 n) p).right_inv (exp_mem_target p g H hzρ hb)
  have ud : ∀ t ∈ Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
    uniqueDiffOn_Icc zero_lt_one
  have dη : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η (derivWithin η (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (ηc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  -- the speed of the path in the chart, computed in two ways
  have dc : ∀ t ∈ Icc (0 : ℝ) 1,
      mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) (σ t)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ (Icc 0 1) t (1 : ℝ)) =
        A z (η t) (derivWithin η (Icc 0 1) t) := by
    intro t ht
    have a1 := (hσ.mdifferentiableOn one_ne_zero t ht).hasMFDerivWithinAt
    have a2 := (mdifferentiableAt_extChartAt (I := 𝓡 n) (src t ht)).hasMFDerivAt
    have a3 : HasDerivWithinAt c _ (Icc 0 1) t :=
      (a2.comp_hasMFDerivWithinAt t a1).hasFDerivWithinAt.hasDerivWithinAt
    have b1 : HasDerivWithinAt (e z ∘ η) (A z (η t) (derivWithin η (Icc 0 1) t)) (Icc 0 1) t :=
      (H.hasFDerivAt z hzρ (η t) (eη t ht).1).comp_hasDerivWithinAt t (dη t ht)
    have b2 : HasDerivWithinAt c (A z (η t) (derivWithin η (Icc 0 1) t)) (Icc 0 1) t :=
      b1.congr (fun s hs => ((eη s hs).2).symm) ((eη t ht).2).symm
    exact (ud t ht).eq_deriv _ a3 b2
  have speed : ∀ t ∈ Icc (0 : ℝ) 1, ‖frame p z (derivWithin η (Icc 0 1) t)‖ₑ ≤
      ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ (Icc 0 1) t (1 : ℝ)‖ₑ := by
    intro t ht
    have sp : ‖frame p z (derivWithin η (Icc 0 1) t)‖ ≤
        ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ (Icc 0 1) t (1 : ℝ)‖ := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
        norm_frame_sq p g hg, norm_sq_eq_chart p g hg (hin t ht).1, dc t ht]
      have x := H.expand z hzρ (η t) (eη t ht).1 (derivWithin η (Icc 0 1) t)
      rw [(eη t ht).2] at x
      exact x
    exact (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal sp).trans (ofReal_norm _).le)
  have k := enorm_clm_sub_le (frame p z) ηc speed
  rw [η0, η1] at k
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  exact k

include H hg in
/-- Rays from `0` go to paths of constant speed. -/
theorem dist_exp_le [IsRiemannianManifold (𝓡 n) N] {z : 𝔼} (hz : z ∈ ball z₀ ρ) {a : 𝔼}
    (ha : a ∈ ball (0 : 𝔼) ρ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    dist ((extChartAt (𝓡 n) p).symm (e z (s • a))) ((extChartAt (𝓡 n) p).symm (e z (t • a))) ≤
      (t - s) * ‖frame p z a‖ := by
  rcases hst.eq_or_lt with rfl | lt
  · simp
  obtain ⟨T, Tc, hT⟩ := H.geodesic z hz a ha
  have sub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  let c : ℝ → 𝔼 := fun u => e z (u • a)
  have ud : UniqueDiffOn ℝ (Icc s t) := uniqueDiffOn_Icc lt
  have dc : ∀ u ∈ Icc s t, HasDerivWithinAt c (T u) (Icc s t) u := fun u hu =>
    (hT u (sub hu)).2.1.mono sub
  have cs : ContDiffOn ℝ 1 c (Icc s t) := by
    refine (contDiffOn_one_iff_derivWithin ud).2
      ⟨fun u hu => (dc u hu).differentiableWithinAt, (Tc.mono sub).congr fun u hu => ?_⟩
    exact (dc u hu).derivWithin (ud u hu)
  let γ : ℝ → N := (extChartAt (𝓡 n) p).symm ∘ c
  have γs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc s t) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.2 cs)
      fun u hu => (hT u (sub hu)).1
  have len : riemannianEDist (𝓡 n) (γ s) (γ t) ≤ pathELength (𝓡 n) γ s t :=
    riemannianEDist_le_pathELength γs rfl rfl hst
  have speed : ∀ u ∈ Icc s t, ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc s t) u (1 : ℝ)‖ₑ ≤
      ENNReal.ofReal ‖frame p z a‖ := by
    intro u hu
    have a1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) c (Icc s t) u
        (ContinuousLinearMap.toSpanSingleton ℝ (T u)) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (dc u hu).hasFDerivWithinAt
    have a2 : HasMFDerivAt 𝓘(ℝ, 𝔼) (𝓡 n) (extChartAt (𝓡 n) p).symm (c u) (frame p (c u)) :=
      ((contMDiffAt_symm p (hT u (sub hu)).1).mdifferentiableAt infty_ne_zero).hasMFDerivAt
    have a3 := (a2.comp_hasMFDerivWithinAt u a1).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (ud u hu))
    have a4 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc s t) u (1 : ℝ) = frame p (c u) (T u) := by
      have e1 := DFunLike.congr_fun a3 (1 : ℝ)
      refine e1.trans ?_
      show frame p (c u) ((1 : ℝ) • T u) = frame p (c u) (T u)
      rw [one_smul]
    rw [a4]
    exact (ofReal_norm _).symm.trans_le
      (ENNReal.ofReal_le_ofReal (norm_frame_eq p g hg (hT u (sub hu)).2.2.1).le)
  have bound : pathELength (𝓡 n) γ s t ≤ ENNReal.ofReal (‖frame p z a‖ * (t - s)) := by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    refine (setLIntegral_mono' measurableSet_Icc speed).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (norm_nonneg _)]
  have k := len.trans bound
  rw [riemannianEDist_eq] at k
  have k2 := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg _) (sub_nonneg.2 hst))).1 k
  rw [mul_comm]
  exact k2

include H hg in
/-- If the ball of radius `L` about `exp a` lies in the domain of the chart, and the distance from
`exp a` to `exp b` is less than `L`, then `‖b - a‖ < L`. -/
theorem norm_frame_sub_lt [IsRiemannianManifold (𝓡 n) N] {z : 𝔼} (hz : z ∈ ball z₀ δ) {a b : 𝔼}
    (ha : a ∈ ball (0 : 𝔼) ρ) (hb : b ∈ ball (0 : 𝔼) ρ) {L : ℝ}
    (h : dist ((extChartAt (𝓡 n) p).symm (e z a)) ((extChartAt (𝓡 n) p).symm (e z b)) < L)
    (hin : ∀ x, dist ((extChartAt (𝓡 n) p).symm (e z a)) x < L →
      x ∈ (extChartAt (𝓡 n) p).source ∧ extChartAt (𝓡 n) p x ∈ ball z₀ δ) :
    ‖frame p z b - frame p z a‖ < L := by
  obtain ⟨_, h0, h1, hσ, hl, hσL⟩ := exists_short_path (n := n) h
  have k := (enorm_frame_sub_le p g hg H hz ha hb hσ h0 h1 fun t ht => hin _ (hσL t ht)).trans_lt hl
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt h)).1 ((ofReal_norm _).trans_lt k)

end Paths

section Exp

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) N]
  (p : N) (g : SmoothMetric (n := n) N)
  (hg : ∀ (x : N) (v w : TangentSpace (𝓡 n) x), inner ℝ v w = g.inner x v w)
  {ρ δ : ℝ}
  {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  (H : IsChartExp (extChartAt (𝓡 n) p).target (chartMetric g p) (extChartAt (𝓡 n) p p) ρ δ e A)

include H in
omit [IsRiemannianManifold (𝓡 n) N] in
/-- The size of the ball on which the chart can be used. -/
theorem exists_radius : ∃ R > 0, ∀ x ∈ ball p R, ∃ z ∈ (extChartAt (𝓡 n) p).target,
    z ∈ ball (extChartAt (𝓡 n) p p) δ ∧ (extChartAt (𝓡 n) p).symm z = x ∧
      ∀ a : 𝔼, ‖frame p z a‖ < R → a ∈ ball (0 : 𝔼) ρ := by
  obtain ⟨C, C0, hC⟩ := eventually_norm_mfderiv_extChartAt_lt (𝓡 n) p
  have near : ∀ᶠ x in 𝓝 p, x ∈ (extChartAt (𝓡 n) p).source ∧
      extChartAt (𝓡 n) p x ∈ ball (extChartAt (𝓡 n) p p) δ ∧
      ∀ (v : TangentSpace (𝓡 n) x) (b : 𝔼),
        mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) x v = b → ‖b‖ ≤ C * ‖v‖ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) p,
      (continuousAt_extChartAt (I := 𝓡 n) p).preimage_mem_nhds (ball_mem_nhds _ H.δ_pos), hC]
      with x h1 h2 h3
    -- the target is `𝔼`, with the norm of `𝔼`
    have k : ∀ L : TangentSpace (𝓡 n) x →L[ℝ] 𝔼, ‖L‖ ≤ C →
        ∀ (v : TangentSpace (𝓡 n) x) (b : 𝔼), L v = b → ‖b‖ ≤ C * ‖v‖ := by
      intro L hL v b hb
      rw [← hb]
      exact L.le_of_opNorm_le hL v
    exact ⟨h1, h2, k (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) x) h3.le⟩
  obtain ⟨R, R0, hR⟩ := Metric.eventually_nhds_iff_ball.1 near
  refine ⟨min R (ρ / C), lt_min R0 (div_pos H.ρ_pos C0), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR x (ball_subset_ball (min_le_left _ _) hx)
  obtain ⟨z, hz, rfl⟩ : ∃ y ∈ (extChartAt (𝓡 n) p).target, (extChartAt (𝓡 n) p).symm y = x :=
    ⟨_, (extChartAt (𝓡 n) p).map_source h1, (extChartAt (𝓡 n) p).left_inv h1⟩
  rw [(extChartAt (𝓡 n) p).right_inv hz] at h2
  refine ⟨z, hz, h2, rfl, fun a ha => ?_⟩
  have k1 : ‖a‖ ≤ C * ‖frame p z a‖ := h3 _ a (mfderiv_chart_frame p hz a)
  have k2 : ‖frame p z a‖ < ρ / C := ha.trans_le (min_le_right _ _)
  rw [mem_ball_zero_iff]
  calc ‖a‖ ≤ C * ‖frame p z a‖ := k1
    _ < C * (ρ / C) := mul_lt_mul_of_pos_left k2 C0
    _ = ρ := mul_div_cancel₀ _ C0.ne'

include H hg in
/-- **Near `p` the manifold has exponential maps that do not shrink distances.** -/
theorem exists_hasExpMaps :
    ∃ r > 0, HasExpMaps p r (fun x : N => TangentSpace (𝓡 n) x) (expAt p e) := by
  obtain ⟨R, R0, hR⟩ := exists_radius p g H
  have dle := H.δ_le
  have inR : ∀ x, dist p x < R → x ∈ (extChartAt (𝓡 n) p).source ∧
      extChartAt (𝓡 n) p x ∈ ball (extChartAt (𝓡 n) p p) δ := by
    intro x hx
    obtain ⟨z, hz, hzb, rfl, -⟩ := hR x (mem_ball'.2 hx)
    refine ⟨(extChartAt (𝓡 n) p).map_target hz, ?_⟩
    rw [(extChartAt (𝓡 n) p).right_inv hz]
    exact hzb
  refine ⟨R / 16, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · -- the image of `0`
    intro x hx
    obtain ⟨z, hz, hzb, rfl, -⟩ := hR x (ball_subset_ball (by linarith) hx)
    have k := expAt_frame p e hz 0
    rw [map_zero, H.zero z (ball_subset_ball dle hzb)] at k
    exact k
  · -- rays have constant speed
    intro x hx v hv s t hs hst ht
    obtain ⟨z, hz, hzb, rfl, hzR⟩ := hR x (ball_subset_ball (by linarith) hx)
    obtain ⟨a, rfl⟩ : ∃ a, frame p z a = v := ⟨_, frame_mfderiv_chart p hz v⟩
    have hv' : ‖frame p z a‖ < 4 * (R / 16) := hv
    have ha := hzR a (by linarith)
    have es : ∀ u : ℝ, expAt p e ((extChartAt (𝓡 n) p).symm z) (u • frame p z a) =
        (extChartAt (𝓡 n) p).symm (e z (u • a)) := fun u =>
      (congrArg (expAt p e _) ((frame p z).map_smul u a).symm).trans (expAt_frame p e hz _)
    exact (congrArg₂ dist (es s) (es t)).trans_le
      (dist_exp_le p g hg H (ball_subset_ball dle hzb) ha hs hst ht)
  · -- distances do not shrink
    intro x hx v w hv hw
    obtain ⟨z, hz, hzb, rfl, hzR⟩ := hR x (ball_subset_ball (by linarith) hx)
    obtain ⟨a, rfl⟩ : ∃ a, frame p z a = v := ⟨_, frame_mfderiv_chart p hz v⟩
    obtain ⟨b, rfl⟩ : ∃ b, frame p z b = w := ⟨_, frame_mfderiv_chart p hz w⟩
    have hv' : ‖frame p z a‖ < 4 * (R / 16) := hv
    have hw' : ‖frame p z b‖ < 4 * (R / 16) := hw
    have ha := hzR a (by linarith)
    have hb := hzR b (by linarith)
    have hzρ := ball_subset_ball dle hzb
    rw [expAt_frame p e hz, expAt_frame p e hz]
    have near : ∀ c ∈ ball (0 : 𝔼) ρ, dist ((extChartAt (𝓡 n) p).symm z)
        ((extChartAt (𝓡 n) p).symm (e z c)) ≤ ‖frame p z c‖ := by
      intro c hc
      have k := dist_exp_le p g hg H hzρ hc le_rfl zero_le_one le_rfl
      rwa [zero_smul, one_smul, H.zero z hzρ, sub_zero, one_mul] at k
    have na := near a ha
    have nb := near b hb
    rw [mem_ball'] at hx
    by_contra hlt
    rw [not_le] at hlt
    have d8 := dist_triangle_left ((extChartAt (𝓡 n) p).symm (e z a))
      ((extChartAt (𝓡 n) p).symm (e z b)) ((extChartAt (𝓡 n) p).symm z)
    obtain ⟨L, L1, L2⟩ := exists_between (lt_min hlt
      (show dist ((extChartAt (𝓡 n) p).symm (e z a)) ((extChartAt (𝓡 n) p).symm (e z b)) <
        R / 2 by linarith))
    have L3 := L2.trans_le (min_le_left _ _)
    have L4 := L2.trans_le (min_le_right _ _)
    have k := norm_frame_sub_lt p g hg H hzb ha hb L1 fun y hy => inR y (by
      have t1 := dist_triangle p ((extChartAt (𝓡 n) p).symm z) y
      have t2 := dist_triangle ((extChartAt (𝓡 n) p).symm z)
        ((extChartAt (𝓡 n) p).symm (e z a)) y
      linarith)
    exact lt_irrefl _ (L3.trans ((norm_sub_rev _ _).trans_lt k))
  · -- near points are reached
    intro x hx y hy
    obtain ⟨z, hz, hzb, rfl, -⟩ := hR x (ball_subset_ball (by linarith) hx)
    have hzρ := ball_subset_ball dle hzb
    rw [mem_ball'] at hx
    have t1 := dist_triangle p ((extChartAt (𝓡 n) p).symm z) y
    obtain ⟨y', -, hyb, rfl, -⟩ := hR y (mem_ball'.2 (by linarith))
    obtain ⟨l, -, hl⟩ := H.inverse z hzb
    obtain ⟨ha, ea⟩ := hl y' hyb
    have h0 : (0 : 𝔼) ∈ ball (0 : 𝔼) ρ := mem_ball_self H.ρ_pos
    refine ⟨frame p z (l y'), le_antisymm ?_ ?_, by rw [expAt_frame p e hz, ea]⟩
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨L, L1, L2⟩ := exists_between (lt_min hlt hy)
      have L3 := L2.trans_le (min_le_left _ _)
      have L4 := L2.trans_le (min_le_right _ _)
      have k := norm_frame_sub_lt p g hg H hzb h0 ha (L := L)
        (by rw [H.zero z hzρ, ea]; exact L1) fun w hw => inR w (by
          rw [H.zero z hzρ] at hw
          have t2 := dist_triangle p ((extChartAt (𝓡 n) p).symm z) w
          linarith)
      have k0 : frame p z (l y') - frame p z 0 = frame p z (l y') := by
        rw [(frame p z).map_zero]
        exact sub_zero _
      rw [k0] at k
      exact lt_irrefl _ (L3.trans k)
    · have k := dist_exp_le p g hg H hzρ ha le_rfl zero_le_one le_rfl
      rwa [zero_smul, one_smul, H.zero z hzρ, sub_zero, one_mul, ea] at k
  · -- a new start on a ray
    intro x hx v hv t ht
    obtain ⟨z, hz, hzb, rfl, hzR⟩ := hR x (ball_subset_ball (by linarith) hx)
    obtain ⟨a, rfl⟩ : ∃ a, frame p z a = v := ⟨_, frame_mfderiv_chart p hz v⟩
    have hv' : ‖frame p z a‖ < 4 * (R / 16) := hv
    have ha := hzR a (by linarith)
    have hzρ := ball_subset_ball dle hzb
    obtain ⟨T, -, hT⟩ := H.geodesic z hzρ a ha
    obtain ⟨u1, -, u3, u4⟩ := hT t ht
    have et : expAt p e ((extChartAt (𝓡 n) p).symm z) (t • frame p z a) =
        (extChartAt (𝓡 n) p).symm (e z (t • a)) :=
      (congrArg (expAt p e _) ((frame p z).map_smul t a).symm).trans (expAt_frame p e hz _)
    -- the point is called `x'`, so that its tangent space does not carry a long name
    suffices key : ∀ x' : N, x' = (extChartAt (𝓡 n) p).symm (e z (t • a)) →
        x' ∈ ball p (4 * (R / 16)) → ∃ w : TangentSpace (𝓡 n) x', ‖w‖ = ‖frame p z a‖ ∧
          expAt p e x' (-(t • w)) = (extChartAt (𝓡 n) p).symm z ∧
          expAt p e x' ((1 - t) • w) = expAt p e ((extChartAt (𝓡 n) p).symm z) (frame p z a) from
      key _ et
    intro x' hx' hm
    subst hx'
    obtain ⟨z', hz', hzb', ez', hzR'⟩ := hR _ (ball_subset_ball (by linarith) hm)
    have e1 : z' = e z (t • a) := by
      rw [← (extChartAt (𝓡 n) p).right_inv hz', ez', (extChartAt (𝓡 n) p).right_inv u1]
    subst e1
    have nT : ‖frame p (e z (t • a)) (T t)‖ = ‖frame p z a‖ := norm_frame_eq p g hg u3
    have hTρ := hzR' (T t) (by rw [nT]; linarith)
    obtain ⟨w1, w2⟩ := u4 (ball_subset_ball dle hzb') hTρ
    refine ⟨frame p (e z (t • a)) (T t), nT, ?_, ?_⟩
    · have m : frame p (e z (t • a)) (-(t • T t)) = -(t • frame p (e z (t • a)) (T t)) :=
        ((frame p (e z (t • a))).map_neg _).trans
          (congrArg Neg.neg ((frame p (e z (t • a))).map_smul t (T t)))
      exact (congrArg (expAt p e _) m.symm).trans
        ((expAt_frame p e u1 _).trans (congrArg (extChartAt (𝓡 n) p).symm w2))
    · exact (congrArg (expAt p e _) ((frame p (e z (t • a))).map_smul (1 - t) (T t)).symm).trans
        ((expAt_frame p e u1 _).trans ((congrArg (extChartAt (𝓡 n) p).symm w1).trans
          (expAt_frame p e hz a).symm))

end Exp

end

end SmoothCAT
