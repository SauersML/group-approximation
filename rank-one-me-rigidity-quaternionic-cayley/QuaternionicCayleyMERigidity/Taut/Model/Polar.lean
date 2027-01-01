/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The surface measure of the sphere as a limit of measures on the ball

Let `μ` be Lebesgue measure on a Euclidean space `E` of dimension at least `2`. The measures with
density `2 s (1 - ‖x‖ ^ 2) ^ (s - 1)` on the unit ball tend to the surface measure of the unit sphere
as `s` tends to `0` (`tendsto_integral_peak`). So a property of all these measures passes to the
surface measure. Here this is used for its behaviour under linear isometries, and in another file for
its behaviour under the isometries of hyperbolic space.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut

/-- The density `2 s (1 - r ^ 2) ^ (s - 1)`. -/
noncomputable def peak (s r : ℝ) : ℝ := 2 * s * (1 - r ^ 2) ^ (s - 1)

theorem one_sub_sq_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < 1 - r ^ 2 := by
  nlinarith [hr.1, hr.2]

theorem peak_nonneg {s r : ℝ} (hs : 0 < s) (hr : r ^ 2 ≤ 1) : 0 ≤ peak s r :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)

theorem hasDerivAt_peak (s : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => -(1 - r ^ 2) ^ s) (r * peak s r) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
    have h := ((hasDerivAt_id r).pow 2).const_sub 1
    simpa using h
  have h2 := (h1.rpow_const (p := s) (Or.inl (one_sub_sq_pos hr).ne')).neg
  refine h2.congr_deriv ?_
  rw [peak]
  ring

theorem continuous_peak_primitive {s : ℝ} (hs : 0 < s) :
    Continuous fun r : ℝ => -(1 - r ^ 2) ^ s :=
  (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hs.le).neg

theorem integrableOn_peak {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r => r * peak s r) (Ioo (0 : ℝ) 1) := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg
    (continuous_peak_primitive hs).continuousOn (fun r hr => hasDerivAt_peak s hr)
    fun r hr => mul_nonneg hr.1.le (peak_nonneg hs (by nlinarith [hr.1, hr.2]))
  exact h.mono_set Ioo_subset_Ioc_self

theorem integral_peak {s : ℝ} (hs : 0 < s) : ∫ r in Ioo (0 : ℝ) 1, r * peak s r = 1 := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg
    (continuous_peak_primitive hs).continuousOn (fun r hr => hasDerivAt_peak s hr)
    fun r hr => mul_nonneg hr.1.le (peak_nonneg hs (by nlinarith [hr.1, hr.2]))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_peak_primitive hs).continuousOn (fun r hr => hasDerivAt_peak s hr)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h1
  rw [h1]
  simp [Real.zero_rpow hs.ne']

/-- The sequence of parameters `1 / (k + 1)`. -/
noncomputable def par (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem par_pos (k : ℕ) : 0 < par k := by
  unfold par
  positivity

theorem tendsto_par : Tendsto par atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendstoUniformlyOn_peak {u : Set ℝ} (hu : IsOpen u) (h1 : (1 : ℝ) ∈ u) :
    TendstoUniformlyOn (fun (k : ℕ) (r : ℝ) => r * peak (par k) r) 0 atTop (Ioo (0 : ℝ) 1 \ u) := by
  obtain ⟨η, hη, hηu⟩ := Metric.isOpen_iff.1 hu 1 h1
  set c : ℝ := 1 - (1 - min η (1 / 2)) ^ 2 with hc
  have hm : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hm' : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hc0 : 0 < c := by nlinarith
  have hb : ∀ k, ∀ r ∈ Ioo (0 : ℝ) 1 \ u, |r * peak (par k) r| ≤ 2 * par k * c⁻¹ := by
    rintro k r ⟨hr, hru⟩
    have hrη : r ≤ 1 - min η (1 / 2) := by
      by_contra hlt
      rw [not_le] at hlt
      refine hru (hηu ?_)
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left η (1 / 2)
      constructor <;> linarith [hr.2]
    have hp := one_sub_sq_pos hr
    have hle : c ≤ 1 - r ^ 2 := by nlinarith [hr.1]
    have h2 : (1 - r ^ 2) ^ (par k - 1) ≤ c⁻¹ := by
      calc (1 - r ^ 2) ^ (par k - 1) ≤ (1 - r ^ 2) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hp (by nlinarith [hr.1])
              (by linarith [par_pos k])
        _ = (1 - r ^ 2)⁻¹ := Real.rpow_neg_one _
        _ ≤ c⁻¹ := inv_anti₀ hc0 hle
    have h3 : 0 ≤ peak (par k) r := peak_nonneg (par_pos k) (by linarith)
    rw [abs_of_nonneg (mul_nonneg hr.1.le h3)]
    calc r * peak (par k) r ≤ 1 * peak (par k) r :=
          mul_le_mul_of_nonneg_right hr.2.le h3
      _ = 2 * par k * (1 - r ^ 2) ^ (par k - 1) := by rw [one_mul, peak]
      _ ≤ 2 * par k * c⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (by linarith [par_pos k])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun k => 2 * par k * c⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_par.const_mul 2).mul_const c⁻¹
  filter_upwards [ht.eventually_lt_const hε] with k hk r hr
  rw [Pi.zero_apply, dist_comm, Real.dist_eq, sub_zero]
  exact (hb k r hr).trans_lt hk

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "dim" => Module.finrank ℝ

/-- The surface measure of the unit sphere. -/
noncomputable abbrev sph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (sphere (0 : E) 1) :=
  (volume : Measure E).toSphere

theorem norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (ξ : sphere (0 : E) 1) : ‖r • (ξ : E)‖ = r := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg hr]

/-- Polar coordinates in the unit ball. -/
theorem integral_ball_eq [Nontrivial E] {H : E → ℝ} (hH : IntegrableOn H (ball 0 1)) :
    ∫ x in ball (0 : E) 1, H x =
      ∫ r in Ioo (0 : ℝ) 1, r ^ (dim E - 1) * ∫ ξ, H (r • (ξ : E)) ∂sph E := by
  set H' : E → ℝ := (ball (0 : E) 1).indicator H with hH'
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p => H' (p.2.1 • p.1.1) with hg
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hem : MeasurableEmbedding (homeomorphUnitSphereProd E) := Homeomorph.measurableEmbedding _
  have hgc : ∀ x : ({0}ᶜ : Set E), g (homeomorphUnitSphereProd E x) = H' x := by
    intro x
    have hx : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [hg, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hint : Integrable g ((sph E).prod (Measure.volumeIoiPow (dim E - 1))) := by
    refine (hmp.integrable_comp_emb hem).1 ?_
    have h1 : g ∘ homeomorphUnitSphereProd E = H' ∘ (Subtype.val : ({0}ᶜ : Set E) → E) :=
      funext hgc
    rw [h1, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact ((integrable_indicator_iff measurableSet_ball).2 hH).integrableOn
  have h2 : ∫ x in ball (0 : E) 1, H x =
      ∫ r, ∫ ξ, g (ξ, r) ∂sph E ∂(Measure.volumeIoiPow (dim E - 1)) := by
    rw [← integral_prod_symm g hint, ← hmp.integral_comp hem]
    simp only [hgc]
    rw [integral_subtype_comap (measurableSet_singleton _).compl H', restrict_compl_singleton,
      hH', integral_indicator measurableSet_ball]
  have h3 : ∀ F : ℝ → ℝ, ∫ r : Ioi (0 : ℝ), F r ∂(Measure.volumeIoiPow (dim E - 1)) =
      ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * F r := by
    intro F
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (dim E - 1)) • F a]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _), smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  rw [h2]
  refine (h3 fun r => ∫ ξ, H' (r • (ξ : E)) ∂sph E).trans ?_
  have h4 : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (dim E - 1) * ∫ ξ, H' (r • (ξ : E)) ∂sph E =
      r ^ (dim E - 1) * ∫ ξ, H (r • (ξ : E)) ∂sph E := by
    intro r hr
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    refine Set.indicator_of_mem ?_ _
    rw [mem_ball_zero_iff, norm_smul_sphere hr.1.le]
    exact hr.2
  rw [← setIntegral_congr_fun measurableSet_Ioo h4]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun r hr => hr.1) fun r hr => ?_
  have hr1 : 1 ≤ r := by
    by_contra hlt
    exact hr.2 ⟨hr.1, not_le.1 hlt⟩
  have h5 : ∀ ξ : sphere (0 : E) 1, H' (r • (ξ : E)) = 0 := fun ξ => by
    refine Set.indicator_of_notMem ?_ _
    rw [mem_ball_zero_iff, norm_smul_sphere (le_of_lt hr.1), not_lt]
    exact hr1
  simp only [h5, integral_zero, mul_zero]

theorem peak_norm_nonneg {s : ℝ} (hs : 0 < s) {x : E} (hx : x ∈ ball (0 : E) 1) :
    0 ≤ peak s ‖x‖ := by
  refine peak_nonneg hs (pow_le_one₀ (norm_nonneg x) (mem_ball_zero_iff.1 hx).le)

theorem integrableOn_peak_norm (hN : 2 ≤ dim E) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : E => peak s ‖x‖) (ball 0 1) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (integrableOn_fun_norm_addHaar (volume : Measure E) (f := peak s)).2 ?_
  have h1 : IntegrableOn (fun r : ℝ => r ^ (dim E - 2) * (r * peak s r)) (Ioo 0 1) := by
    refine Integrable.bdd_mul (c := 1) (integrableOn_peak hs)
      (continuous_pow _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (pow_nonneg hr.1.le _)]
    exact pow_le_one₀ hr.1.le hr.2.le
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioo
  change r ^ (dim E - 2) * (r * peak s r) = r ^ (dim E - 1) • peak s r
  rw [← mul_assoc, ← pow_succ, smul_eq_mul]
  congr 2
  omega

theorem integrableOn_mul_peak (hN : 2 ≤ dim E) {s : ℝ} (hs : 0 < s) {G : E → ℝ}
    (hG : ContinuousOn G (closedBall 0 1)) :
    IntegrableOn (fun x : E => G x * peak s ‖x‖) (ball 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hG
  refine Integrable.bdd_mul (c := C) (integrableOn_peak_norm hN hs)
    ((hG.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (ball_subset_closedBall hx)

/-- The measures with density `2 s (1 - ‖x‖ ^ 2) ^ (s - 1)` on the ball tend to the surface measure of
the sphere. -/
theorem tendsto_integral_peak (hN : 2 ≤ dim E) {G : E → ℝ} (hG : ContinuousOn G (closedBall 0 1)) :
    Tendsto (fun k => ∫ x in ball (0 : E) 1, G x * peak (par k) ‖x‖) atTop
      (𝓝 (∫ ξ, G (ξ : E) ∂sph E)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hG
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ξ : sphere (0 : E) 1, r • (ξ : E) ∈ closedBall (0 : E) 1 :=
    fun r hr ξ => by
      rw [mem_closedBall_zero_iff, norm_smul_sphere hr.1]
      exact hr.2
  have hcg : ContinuousOn (fun r : ℝ => ∫ ξ, G (r • (ξ : E)) ∂sph E) (Icc 0 1) := by
    refine continuousOn_of_dominated (bound := fun _ => C) (fun r hr => ?_) (fun r hr => ?_)
      (integrable_const C) ?_
    · have : Continuous fun ξ : sphere (0 : E) 1 => G (r • (ξ : E)) :=
        hG.comp_continuous (by fun_prop) (hmem r hr)
      exact this.aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => hC _ (hmem r hr ξ)
    · refine Eventually.of_forall fun ξ => ?_
      exact hG.comp (by fun_prop) fun r hr => hmem r hr ξ
  have hcg' : ContinuousOn (fun r : ℝ => r ^ (dim E - 2) * ∫ ξ, G (r • (ξ : E)) ∂sph E)
      (Icc 0 1) := (continuous_pow _).continuousOn.mul hcg
  have h1 : ∀ k, ∫ x in ball (0 : E) 1, G x * peak (par k) ‖x‖ =
      ∫ r in Ioo (0 : ℝ) 1, (r * peak (par k) r) •
        (r ^ (dim E - 2) * ∫ ξ, G (r • (ξ : E)) ∂sph E) := by
    intro k
    rw [integral_ball_eq (integrableOn_mul_peak hN (par_pos k) hG)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h2 : ∀ ξ : sphere (0 : E) 1, G (r • (ξ : E)) * peak (par k) ‖r • (ξ : E)‖ =
        G (r • (ξ : E)) * peak (par k) r := fun ξ => by rw [norm_smul_sphere hr.1.le]
    have h3 : r ^ (dim E - 1) = r * r ^ (dim E - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    simp only [h2]
    rw [integral_mul_const, h3, smul_eq_mul]
    ring
  have h4 : Tendsto (fun r : ℝ => r ^ (dim E - 2) * ∫ ξ, G (r • (ξ : E)) ∂sph E)
      (𝓝[Ioo 0 1] 1) (𝓝 (∫ ξ, G (ξ : E) ∂sph E)) := by
    have h5 := (hcg' 1 (right_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_mono 1 Ioo_subset_Icc_self)
    simpa using h5
  simp only [h1]
  refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto measurableSet_Ioo
    measurableSet_Ioo Subset.rfl self_mem_nhdsWithin (by simp) ?_ ?_ ?_ ?_ ?_ h4
  · exact Eventually.of_forall fun k r hr =>
      mul_nonneg hr.1.le (peak_nonneg (par_pos k) (by nlinarith [hr.1, hr.2]))
  · exact fun u hu h1u => tendstoUniformlyOn_peak hu h1u
  · simp only [integral_peak (par_pos _)]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun k => (integrableOn_peak (par_pos k)).aestronglyMeasurable
  · exact (hcg'.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- The same for a sequence of functions that converges uniformly on the closed ball. -/
theorem tendsto_integral_peak_of_uniform (hN : 2 ≤ dim E) {G : E → ℝ} {F : ℕ → E → ℝ}
    (hG : ContinuousOn G (closedBall 0 1)) (hF : ∀ k, ContinuousOn (F k) (closedBall 0 1))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) 1, |F k x - G x| ≤ e k) :
    Tendsto (fun k => ∫ x in ball (0 : E) 1, F k x * peak (par k) ‖x‖) atTop
      (𝓝 (∫ ξ, G (ξ : E) ∂sph E)) := by
  have h1 := tendsto_integral_peak hN hG
  have h2 := he.mul (tendsto_integral_peak (E := E) hN (G := fun _ => 1) continuousOn_const)
  rw [zero_mul] at h2
  have h3 : Tendsto (fun k => (∫ x in ball (0 : E) 1, F k x * peak (par k) ‖x‖) -
      ∫ x in ball (0 : E) 1, G x * peak (par k) ‖x‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hle] with k hk
    rw [← integral_sub (integrableOn_mul_peak hN (par_pos k) (hF k))
      (integrableOn_mul_peak hN (par_pos k) hG), ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((integrableOn_mul_peak hN (par_pos k) (continuousOn_const (c := (1 : ℝ)))).const_mul (e k)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hp := peak_norm_nonneg (par_pos k) hx
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hp, one_mul]
    exact mul_le_mul_of_nonneg_right (hk x (ball_subset_closedBall hx)) hp
  have h4 := h3.add h1
  simpa using h4

/-- The surface measure is invariant under linear isometries. -/
theorem integral_sph_comp (hN : 2 ≤ dim E) (T : E ≃ₗᵢ[ℝ] E) {G : E → ℝ} (hG : Continuous G) :
    ∫ ξ, G (T (ξ : E)) ∂sph E = ∫ ξ, G (ξ : E) ∂sph E := by
  have h1 := tendsto_integral_peak hN (hG.comp T.continuous).continuousOn
  have h2 := tendsto_integral_peak hN hG.continuousOn
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  have h3 := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
    (fun x => G x * peak (par k) ‖x‖) (ball 0 1)
  have h4 : T ⁻¹' ball (0 : E) 1 = ball 0 1 := by
    ext x
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, T.norm_map]
  rw [h4] at h3
  rw [← h3]
  simp only [T.norm_map, Function.comp_apply]

/-- The second moments of the surface measure. -/
theorem integral_sph_inner_sq (hN : 2 ≤ dim E) (v : E) :
    dim E * ∫ ξ, ⟪(ξ : E), v⟫ ^ 2 ∂sph E = ‖v‖ ^ 2 * (sph E).real univ := by
  have hc : ∀ w : E, Continuous fun x : E => ⟪x, w⟫ ^ 2 := fun w => by fun_prop
  have h1 : ∀ w w' : E, ‖w‖ = ‖w'‖ →
      ∫ ξ, ⟪(ξ : E), w⟫ ^ 2 ∂sph E = ∫ ξ, ⟪(ξ : E), w'⟫ ^ 2 ∂sph E := by
    intro w w' h
    set T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (w - w'))ᗮ.reflection with hT
    have h2 : T w = w' := Submodule.reflection_sub h
    rw [← integral_sph_comp hN T (hc w'), ← h2]
    simp only [LinearIsometryEquiv.inner_map_map]
  set b := stdOrthonormalBasis ℝ E with hb
  have h3 : ∀ i, ∫ ξ, ⟪(ξ : E), v⟫ ^ 2 ∂sph E = ‖v‖ ^ 2 * ∫ ξ, ⟪(ξ : E), b i⟫ ^ 2 ∂sph E := by
    intro i
    rw [h1 v (‖v‖ • b i) (by rw [norm_smul, norm_norm, b.norm_eq_one, mul_one]),
      ← integral_const_mul]
    simp only [real_inner_smul_right, mul_pow]
  have h4 : ∑ i, ∫ ξ, ⟪(ξ : E), b i⟫ ^ 2 ∂sph E = (sph E).real univ := by
    rw [← integral_finsetSum]
    · have h5 : ∀ ξ : sphere (0 : E) 1, ∑ i, ⟪(ξ : E), b i⟫ ^ 2 = 1 := fun ξ => by
        have h6 := b.sum_sq_norm_inner_left (ξ : E)
        rw [mem_sphere_zero_iff_norm.1 ξ.2, one_pow] at h6
        refine Eq.trans ?_ h6
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      simp only [h5, integral_const, smul_eq_mul, mul_one]
    · intro i _
      have h7 : Continuous fun ξ : sphere (0 : E) 1 => ⟪(ξ : E), b i⟫ ^ 2 :=
        (hc (b i)).comp continuous_subtype_val
      exact h7.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h5 : ∑ _i : Fin (dim E), ∫ ξ, ⟪(ξ : E), v⟫ ^ 2 ∂sph E =
      ‖v‖ ^ 2 * (sph E).real univ := by
    rw [← h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h3 i
  rw [← h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Sphere

end QuaternionicCayleyMERigidity.Lib.Taut
