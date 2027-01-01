/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Stokes.Algebra
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Connected.Clopen

/-!
# A function whose integral against every divergence is zero is constant

`constancyTest`: on a connected open set `U` there are countably many smooth fields with compact
support in `U` such that every locally integrable function `D` with `∫ D div ξ = 0` for these fields
`ξ` is constant almost everywhere on `U`.

*The reason.* The fields are `x ↦ φ_n (y - x) • b_j`, with a sequence of bump functions `φ_n` whose
supports shrink to `0`, the points `y` of a countable dense set, and a basis `b_j`. The integral of
`D` against their divergences is, up to the sign, the `j`-th derivative at `y` of the mean of `D`
with the weight `φ_n`. This mean is a smooth function whose derivative vanishes on a dense set. So
it is constant on small balls, and for `n → ∞` it converges to `D` almost everywhere. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Stokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The test fields -/

/-- The bump function that is `1` on the ball of radius `1 / (n + 1)` and has its support in the
ball of radius `2 / (n + 1)`. -/
def bump (E : Type*) [NormedAddCommGroup E] (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two (by positivity)

theorem tendsto_bump_rOut (E : Type*) [NormedAddCommGroup E] :
    Tendsto (fun n ↦ (bump E n).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h
  exact h.congr fun n ↦ mul_one_div _ _

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The bump function with integral `1`. -/
def weight (n : ℕ) : E → ℝ := (bump E n).normed μ

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem contDiff_weight (n : ℕ) : ContDiff ℝ ∞ (weight μ n) := (bump E n).contDiff_normed

theorem hasCompactSupport_weight (n : ℕ) : HasCompactSupport (weight μ n) :=
  (bump E n).hasCompactSupport_normed

theorem tsupport_weight (n : ℕ) : tsupport (weight μ n) = Metric.closedBall 0 (bump E n).rOut :=
  (bump E n).tsupport_normed_eq

/-- The field `x ↦ φ_n (y - x) • b_j`. -/
def test (n : ℕ) (y : E) (j : Fin (Module.finrank ℝ E)) (x : E) : E :=
  weight μ n (y - x) • Module.finBasis ℝ E j

variable (n : ℕ) (y : E) (j : Fin (Module.finrank ℝ E))

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem contDiff_test : ContDiff ℝ ∞ (test μ n y j) := by
  have h : ContDiff ℝ ∞ fun x : E ↦ y - x := contDiff_const.sub contDiff_id
  have h1 : ContDiff ℝ ∞ fun x : E ↦ weight μ n (y - x) := (contDiff_weight μ n).comp h
  have h2 : ContDiff ℝ ∞ fun _ : E ↦ Module.finBasis ℝ E j := contDiff_const
  exact h1.smul h2

/-- Outside the ball around `y` the point `y - x` is outside the support of the weight. -/
theorem notMem_tsupport_weight {x : E} (hx : x ∉ Metric.closedBall y (bump E n).rOut) :
    y - x ∉ tsupport (weight μ n) := by
  rw [tsupport_weight, mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm]
  exact fun h ↦ hx (Metric.mem_closedBall.2 h)

theorem tsupport_test_subset :
    tsupport (test μ n y j) ⊆ Metric.closedBall y (bump E n).rOut := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra h
  refine hx ?_
  have h0 : weight μ n (y - x) = 0 :=
    image_eq_zero_of_notMem_tsupport (notMem_tsupport_weight μ n y h)
  rw [test, h0, zero_smul]

theorem hasCompactSupport_test : HasCompactSupport (test μ n y j) :=
  (isCompact_closedBall y (bump E n).rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_test_subset μ n y j)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem divergence_test (x : E) :
    divergence (test μ n y j) x =
      -(fderiv ℝ (weight μ n) (y - x) (Module.finBasis ℝ E j)) := by
  have h1 : HasFDerivAt (fun x : E ↦ y - x) (-ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_sub y
  have hd : Differentiable ℝ (weight μ n) :=
    ((contDiff_weight μ n).of_le (mod_cast le_top) : ContDiff ℝ 1 _).differentiable one_ne_zero
  have h2 : HasFDerivAt (weight μ n) (fderiv ℝ (weight μ n) (y - x)) (y - x) :=
    (hd (y - x)).hasFDerivAt
  have h3 : HasFDerivAt (fun x : E ↦ weight μ n (y - x))
      ((fderiv ℝ (weight μ n) (y - x)).comp (-ContinuousLinearMap.id ℝ E)) x := h2.comp x h1
  have h4 : HasFDerivAt (test μ n y j)
      (((fderiv ℝ (weight μ n) (y - x)).comp (-ContinuousLinearMap.id ℝ E)).smulRight
        (Module.finBasis ℝ E j)) x := h3.smul_const _
  rw [divergence, h4.fderiv]
  have h5 := LinearMap.trace_smulRight
    (((fderiv ℝ (weight μ n) (y - x)).comp (-ContinuousLinearMap.id ℝ E) : E →L[ℝ] ℝ) :
      E →ₗ[ℝ] ℝ) (Module.finBasis ℝ E j)
  refine Eq.trans h5 ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-! ### Means with the weights -/

section Means

variable {μ} {g : E → ℝ}

/-- The mean of `g` around `y` with the weight `φ_n`. -/
def mean (μ : Measure E) (g : E → ℝ) (n : ℕ) : E → ℝ :=
  g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] weight μ n

theorem contDiff_mean (hg : LocallyIntegrable g μ) (n : ℕ) : ContDiff ℝ 1 (mean μ g n) := by
  have h : ContDiff ℝ ∞ (mean μ g n) :=
    (hasCompactSupport_weight μ n).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg
      (contDiff_weight μ n)
  exact h.of_le (mod_cast le_top)

/-- The derivative of the mean falls on the weight. -/
theorem fderiv_mean_apply (hg : LocallyIntegrable g μ) (n : ℕ) (y v : E) :
    fderiv ℝ (mean μ g n) y v = ∫ t, g t * fderiv ℝ (weight μ n) (y - t) v ∂μ := by
  have hw : ContDiff ℝ 1 (weight μ n) := (contDiff_weight μ n).of_le (mod_cast le_top)
  have h1 := (hasCompactSupport_weight μ n).hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hg hw y
  have h2 := convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hg
    ((hasCompactSupport_weight μ n).fderiv ℝ) (hw.continuous_fderiv one_ne_zero) y v
  have h3 : fderiv ℝ (mean μ g n) y = _ := h1.fderiv
  rw [h3]
  exact h2

/-- For almost every point the means converge to the value of the function. -/
theorem ae_tendsto_mean (hg : LocallyIntegrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ mean μ g n x) atTop (𝓝 (g x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := bump E)
    (l := atTop) (K := 2) (tendsto_bump_rOut E)
    (Eventually.of_forall fun n ↦ (mul_one_div (2 : ℝ) ((n : ℝ) + 1)).ge) hg
  filter_upwards [h] with x hx
  refine hx.congr fun n ↦ ?_
  have h1 : mean μ g n x = ∫ t, g (x - t) • weight μ n t ∂μ := convolution_lsmul_swap
  rw [h1, convolution_lsmul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul]
  exact mul_comm _ _

end Means

/-! ### Balls -/

variable {μ}

/-- A function that passes the countably many tests is constant almost everywhere on every ball of
radius `r` whose double is in `U`. -/
theorem exists_const_on_ball {U : Set E} {D : E → ℝ} (hD : LocallyIntegrableOn D U μ)
    (htest : ∀ (n k : ℕ) (j : Fin (Module.finrank ℝ E)),
      Metric.closedBall (TopologicalSpace.denseSeq E k) (bump E n).rOut ⊆ U →
        ∫ x, D x * divergence (test μ n (TopologicalSpace.denseSeq E k) j) x ∂μ = 0)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hU : Metric.closedBall x₀ (2 * r) ⊆ U) :
    ∃ c, ∀ᵐ x ∂μ, x ∈ Metric.ball x₀ r → D x = c := by
  set g : E → ℝ := indicator (Metric.closedBall x₀ (2 * r)) D with hgdef
  have hg : LocallyIntegrable g μ :=
    ((hD.integrableOn_compact_subset hU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall).locallyIntegrable
  -- the derivative of the mean vanishes on the ball
  have hzero : ∀ n, (bump E n).rOut < r → ∀ y ∈ Metric.ball x₀ r,
      fderiv ℝ (mean μ g n) y = 0 := by
    intro n hn
    have hdense : ∀ k, TopologicalSpace.denseSeq E k ∈ Metric.ball x₀ r →
        fderiv ℝ (mean μ g n) (TopologicalSpace.denseSeq E k) = 0 := by
      intro k hk
      have hsub : Metric.closedBall (TopologicalSpace.denseSeq E k) (bump E n).rOut ⊆
          Metric.closedBall x₀ (2 * r) := by
        refine Metric.closedBall_subset_closedBall' ?_
        have h := Metric.mem_ball.1 hk
        linarith
      apply ContinuousLinearMap.coe_injective
      refine (Module.finBasis ℝ E).ext fun j ↦ ?_
      have h1 : ∫ t, g t * fderiv ℝ (weight μ n) (TopologicalSpace.denseSeq E k - t)
          (Module.finBasis ℝ E j) ∂μ =
          ∫ t, -(D t * divergence (test μ n (TopologicalSpace.denseSeq E k) j) t) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [divergence_test]
        by_cases ht : t ∈ Metric.closedBall x₀ (2 * r)
        · rw [hgdef, indicator_of_mem ht]
          ring
        · have h2 : fderiv ℝ (weight μ n) (TopologicalSpace.denseSeq E k - t) = 0 :=
            fderiv_of_notMem_tsupport ℝ
              (notMem_tsupport_weight μ n _ fun h ↦ ht (hsub h))
          rw [h2, zero_apply, neg_zero, mul_zero, mul_zero, neg_zero]
      rw [integral_neg, htest n k j (hsub.trans hU), neg_zero] at h1
      exact (fderiv_mean_apply hg n _ _).trans h1
    have hclosed : IsClosed {y | fderiv ℝ (mean μ g n) y = 0} :=
      isClosed_eq ((contDiff_mean hg n).continuous_fderiv one_ne_zero) continuous_const
    have hsubset : closure (Metric.ball x₀ r ∩ range (TopologicalSpace.denseSeq E)) ⊆
        {y | fderiv ℝ (mean μ g n) y = 0} := by
      refine closure_minimal ?_ hclosed
      rintro z ⟨hz, k, rfl⟩
      exact hdense k hz
    intro y hy
    exact hsubset (Dense.open_subset_closure_inter (TopologicalSpace.denseRange_denseSeq E)
      Metric.isOpen_ball hy)
  -- so the mean is constant on the ball
  have hconst : ∀ n, (bump E n).rOut < r → ∀ y ∈ Metric.ball x₀ r,
      mean μ g n y = mean μ g n x₀ := by
    intro n hn y hy
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected
      ((contDiff_mean hg n).differentiable one_ne_zero).differentiableOn
      (fun z hz ↦ hzero n hn z hz) hy (Metric.mem_ball_self hr)
  have hev : ∀ᶠ n in atTop, (bump E n).rOut < r := (tendsto_order.1 (tendsto_bump_rOut E)).2 r hr
  by_cases hlim : ∃ c, Tendsto (fun n ↦ mean μ g n x₀) atTop (𝓝 c)
  · obtain ⟨c, hc⟩ := hlim
    refine ⟨c, ?_⟩
    filter_upwards [ae_tendsto_mean hg] with x hx hxr
    have h1 : Tendsto (fun n ↦ mean μ g n x) atTop (𝓝 c) :=
      hc.congr' (hev.mono fun n hn ↦ (hconst n hn x hxr).symm)
    have h2 : g x = c := tendsto_nhds_unique hx h1
    have hmem : x ∈ Metric.closedBall x₀ (2 * r) := by
      have h := Metric.mem_ball.1 hxr
      refine Metric.mem_closedBall.2 ?_
      linarith
    rw [← h2, hgdef, indicator_of_mem hmem]
  · refine ⟨0, ?_⟩
    filter_upwards [ae_tendsto_mean hg] with x hx hxr
    exact absurd ⟨g x, hx.congr' (hev.mono fun n hn ↦ hconst n hn x hxr)⟩ hlim

/-! ### Connected open sets -/

variable (μ) in
/-- **A function whose integral against every divergence is `0` is constant**, tested with countably
many fields. -/
theorem constancyTest : ConstancyTest μ := by
  intro U hU hUc
  refine ⟨{ξ | ∃ (n k : ℕ) (j : Fin (Module.finrank ℝ E)),
    Metric.closedBall (TopologicalSpace.denseSeq E k) (bump E n).rOut ⊆ U ∧
      ξ = test μ n (TopologicalSpace.denseSeq E k) j}, ?_, ?_, ?_⟩
  · refine (countable_range fun p : ℕ × ℕ × Fin (Module.finrank ℝ E) ↦
      test μ p.1 (TopologicalSpace.denseSeq E p.2.1) p.2.2).mono ?_
    rintro ξ ⟨n, k, j, -, rfl⟩
    exact ⟨(n, k, j), rfl⟩
  · rintro ξ ⟨n, k, j, h, rfl⟩
    exact ⟨contDiff_test μ n _ j, hasCompactSupport_test μ n _ j,
      (tsupport_test_subset μ n _ j).trans h⟩
  · intro D hD htest
    have hloc : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, ∀ᵐ y ∂μ, y ∈ Metric.ball x r → D y = c := by
      intro x hx
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
      have hsub : Metric.closedBall x (2 * (ε / 4)) ⊆ U :=
        (Metric.closedBall_subset_ball (by linarith)).trans hεU
      have hr : 0 < ε / 4 := by linarith
      exact ⟨ε / 4, hr, exists_const_on_ball hD
        (fun n k j h ↦ htest _ ⟨n, k, j, h, rfl⟩) hr hsub⟩
    choose! r hr c hc using hloc
    have hnear : ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, c x = c y := by
      intro x hx
      filter_upwards [inter_mem_nhdsWithin U (Metric.ball_mem_nhds x (hr x hx))] with y hy
      by_contra hne
      have hpos : 0 < μ (Metric.ball x (r x) ∩ Metric.ball y (r y)) :=
        (Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos μ
          ⟨y, hy.2, Metric.mem_ball_self (hr y hy.1)⟩
      refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [hc x hx, hc y hy.1] with z h1 h2 h3
      exact hne ((h1 h3.1).symm.trans (h2 h3.2))
    have hglobal : ∀ x ∈ U, ∀ y ∈ U, c x = c y := fun x hx y hy ↦
      hUc.induction₂ (fun a b ↦ c a = c b) hnear (fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2)
        (fun _ _ _ _ h ↦ h.symm) hx hy
    rcases U.eq_empty_or_nonempty with hempty | ⟨x₁, hx₁⟩
    · refine ⟨0, ?_⟩
      rw [ae_restrict_iff' hU.measurableSet]
      exact ae_of_all _ fun x hx ↦ (eq_empty_iff_forall_notMem.1 hempty x hx).elim
    · refine ⟨c x₁, ?_⟩
      rw [ae_restrict_iff' hU.measurableSet, ae_iff]
      refine measure_null_of_locally_null _ fun x hx ↦ ?_
      have hx' : x ∈ U := by
        by_contra h0
        exact hx fun h1 ↦ absurd h1 h0
      refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (hr x hx')), ?_⟩
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hc x hx'] with z hz hzS
      exact hzS.1 fun _ ↦ (hz hzS.2).trans (hglobal x hx' x₁ hx₁)

end QuaternionicCayleyMERigidity.Lib.Taut.Stokes
