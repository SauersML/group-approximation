/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Stokes.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The integral of the Jacobian determinant does not see changes inside

`jacobianIntegralEq`: if two Lipschitz maps `Q`, `Q'` are equal outside a compact set `K`, then
`∫_K det DQ = ∫_K det DQ'`.

*The reason.* For small `t > 0` the maps `x ↦ x + t Q x` and `x ↦ x + t Q' x` are bijections of the
space that are equal outside `K`. So they have the same image of `K`, and by the change of variables
`∫_K det (1 + t DQ)` and `∫_K det (1 + t DQ')` are the volume of this image. Now `det DQ` is the
highest coefficient of the polynomial `det (1 + t DQ)` in `t`, hence a fixed combination of its
values at finitely many small `t` (`exists_det_eq_sum`). No smoothing and no second derivative is
needed.

The idea to compare volumes along `x + t Q x`, where they are polynomials in `t`, is that of
J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed point theorem*,
Amer. Math. Monthly 85 (1978), 521-524, and of C. A. Rogers, *A less strange version of Milnor's
proof of Brouwer's fixed-point theorem*, Amer. Math. Monthly 87 (1980), 525-527.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped NNReal ENNReal MeasureTheory Topology

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Stokes

theorem lipschitzWith_smul_comp {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {C : ℝ≥0} {Q : X → F} (hQ : LipschitzWith C Q) (t : ℝ) :
    LipschitzWith (‖t‖₊ * C) fun x ↦ t • Q x :=
  (lipschitzWith_smul t).comp hQ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The identity plus a contraction is a bijection. -/
theorem bijective_add {K : ℝ≥0} (hK : K < 1) {g : E → E} (hg : LipschitzWith K g) :
    Bijective fun x ↦ x + g x := by
  have hc : ∀ y : E, ContractingWith K fun x ↦ y - g x := by
    intro y
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x x' ↦ ?_⟩
    rw [dist_sub_left]
    exact hg.dist_le_mul x x'
  constructor
  · intro x x' h
    have h' : x + g x = x' + g x' := h
    have h1 : (x + g x) - g x = x := add_sub_cancel_right _ _
    have h2 : (x + g x) - g x' = x' := by rw [h', add_sub_cancel_right]
    exact (hc (x + g x)).fixedPoint_unique' h1 h2
  · intro y
    refine ⟨ContractingWith.fixedPoint _ (hc y), ?_⟩
    have h : y - g (ContractingWith.fixedPoint _ (hc y)) = ContractingWith.fixedPoint _ (hc y) :=
      (hc y).fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.1 h).symm

/-- For small `t > 0`, depending only on the Lipschitz constant `C`, the map `t • Q` is a
contraction and all determinants `det (1 + t A)`, `‖A‖ ≤ C`, are positive. -/
theorem exists_small (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : ℝ≥0) : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → ‖t‖₊ * C < 1 ∧
      ∀ A : E →L[ℝ] E, ‖A‖ ≤ C → 0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  have hopen : IsOpen {B : E →L[ℝ] E | 0 < B.det} :=
    isOpen_lt continuous_const ContinuousLinearMap.continuous_det
  have hid : ContinuousLinearMap.id ℝ E ∈ {B : E →L[ℝ] E | 0 < B.det} := by
    rw [Set.mem_setOf_eq, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ hid
  have hC : (0 : ℝ) < C + 1 := by positivity
  refine ⟨min 1 δ / (C + 1), div_pos (lt_min one_pos hδ) hC, fun t ht0 ht ↦ ?_⟩
  have htC : t * C < min 1 δ := by
    have h1 : t * (C + 1) < min 1 δ := (lt_div_iff₀ hC).1 ht
    have h2 : t * ((C : ℝ) + 1) = t * C + t := by ring
    linarith
  constructor
  · refine NNReal.coe_lt_coe.1 ?_
    rw [NNReal.coe_mul, coe_nnnorm, Real.norm_of_nonneg ht0.le, NNReal.coe_one]
    exact htC.trans_le (min_le_left _ _)
  · intro A hA
    have hmem : ContinuousLinearMap.id ℝ E + t • A ∈
        Metric.ball (ContinuousLinearMap.id ℝ E) δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_left hA ht0.le).trans_lt (htC.trans_le (min_le_right _ _))
    exact hball hmem

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Lipschitz maps carry null sets to null sets. -/
theorem measure_image_eq_zero {C : ℝ≥0} {Q : E → E} (hQ : LipschitzWith C Q) {s : Set E}
    (hs : μ s = 0) : μ (Q '' s) = 0 := by
  have h1 : μ ≪ μH[(Module.finrank ℝ E : ℝ)] := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : μH[(Module.finrank ℝ E : ℝ)] ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  refine h1 (nonpos_iff_eq_zero.1 ?_)
  have h3 := hQ.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ E)) s
  rwa [h2 hs, mul_zero] at h3

/-- A continuous function of the derivative and the point is integrable on compact sets. -/
theorem integrableOn_comp_fderiv {C : ℝ≥0} {Q : E → E} (hQ : LipschitzWith C Q)
    {G : (E →L[ℝ] E) × E → ℝ} (hG : Continuous G) {K : Set E} (hK : IsCompact K) :
    IntegrableOn (fun x ↦ G (fderiv ℝ Q x, x)) K μ := by
  have hcomp := (isCompact_closedBall (0 : E →L[ℝ] E) (C : ℝ)).prod hK
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
  refine IntegrableOn.of_bound hK.measure_lt_top ?_ M ?_
  · exact (hG.measurable.comp
      ((measurable_fderiv ℝ Q).prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hM _ ⟨mem_closedBall_zero_iff.2 (norm_fderiv_le_of_lipschitz ℝ hQ), hx⟩

/-- The determinant is integrable on compact sets. -/
theorem integrableOn_det {C : ℝ≥0} {Q : E → E} (hQ : LipschitzWith C Q) {K : Set E}
    (hK : IsCompact K) : IntegrableOn (fun x ↦ (fderiv ℝ Q x).det) K μ :=
  integrableOn_comp_fderiv hQ (G := fun p ↦ p.1.det)
    (ContinuousLinearMap.continuous_det.comp continuous_fst) hK

/-- **The change of variables near the identity**: the integral of `det (1 + t DQ)` over `K` is the
volume of the image of `K` under `x ↦ x + t Q x`. -/
theorem setIntegral_det_eq {C : ℝ≥0} {Q : E → E} (hQ : LipschitzWith C Q) {t : ℝ}
    (ht : ‖t‖₊ * C < 1)
    (hpos : ∀ A : E →L[ℝ] E, ‖A‖ ≤ C → 0 < (ContinuousLinearMap.id ℝ E + t • A).det)
    {K : Set E} (hK : MeasurableSet K) :
    ∫ x in K, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x).det ∂μ =
      (μ ((fun x ↦ x + t • Q x) '' K)).toReal := by
  have hlip := lipschitzWith_smul_comp hQ t
  have hΦ : LipschitzWith (1 + ‖t‖₊ * C) fun x ↦ x + t • Q x := LipschitzWith.id.add hlip
  have hbij := bijective_add ht hlip
  have hD : MeasurableSet {x | DifferentiableAt ℝ Q x} := measurableSet_of_differentiableAt ℝ Q
  have hnull : μ {x | DifferentiableAt ℝ Q x}ᶜ = 0 := ae_iff.1 (hQ.ae_differentiableAt (μ := μ))
  have hderiv : ∀ x ∈ K ∩ {x | DifferentiableAt ℝ Q x},
      HasFDerivWithinAt (fun x ↦ x + t • Q x)
        (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x) (K ∩ {x | DifferentiableAt ℝ Q x}) x := by
    intro x hx
    have hx' : DifferentiableAt ℝ Q x := hx.2
    exact ((hasFDerivAt_id x).add (hx'.hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have harea := lintegral_abs_det_fderiv_eq_addHaar_image μ (hK.inter hD) hderiv
    hbij.injective.injOn
  have himage : μ ((fun x ↦ x + t • Q x) '' K) =
      μ ((fun x ↦ x + t • Q x) '' (K ∩ {x | DifferentiableAt ℝ Q x})) := by
    refine le_antisymm ?_ (measure_mono (image_mono inter_subset_left))
    have hcover : (fun x ↦ x + t • Q x) '' K ⊆
        (fun x ↦ x + t • Q x) '' (K ∩ {x | DifferentiableAt ℝ Q x}) ∪
          (fun x ↦ x + t • Q x) '' {x | DifferentiableAt ℝ Q x}ᶜ := by
      rw [← image_union]
      refine image_mono fun x hx ↦ ?_
      by_cases h : DifferentiableAt ℝ Q x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
    rw [measure_image_eq_zero hΦ hnull, add_zero]
  have hset : (K ∩ {x | DifferentiableAt ℝ Q x} : Set E) =ᵐ[μ] K :=
    inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hnull)
  have hmeas : Measurable fun x ↦ (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x).det := by
    have hcont : Continuous fun A : E →L[ℝ] E ↦ (ContinuousLinearMap.id ℝ E + t • A).det :=
      ContinuousLinearMap.continuous_det.comp
        (continuous_const.add (continuous_id.const_smul t))
    exact hcont.measurable.comp (measurable_fderiv ℝ Q)
  have hdet : ∀ x, 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x).det := fun x ↦
    hpos _ (norm_fderiv_le_of_lipschitz ℝ hQ)
  have hI : ∫ x in K, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x).det ∂μ =
      ENNReal.toReal (∫⁻ x in K,
        ENNReal.ofReal (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x).det ∂μ) :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hdet x).le)
      hmeas.aestronglyMeasurable
  rw [hI, himage, ← harea, setLIntegral_congr hset]
  refine congrArg ENNReal.toReal (lintegral_congr fun x ↦ ?_)
  rw [abs_of_pos (hdet x)]

variable (μ) in
/-- **The integral of the Jacobian determinant does not see changes inside.** -/
theorem jacobianIntegralEq : JacobianIntegralEq μ := by
  rintro Q Q' K ⟨C, hQ⟩ ⟨C', hQ'⟩ hK heq
  obtain ⟨ε, hε, hsmall⟩ := exists_small E C
  obtain ⟨ε', hε', hsmall'⟩ := exists_small E C'
  obtain ⟨s, c, hs, hdet⟩ := exists_det_eq_sum E (lt_min hε hε')
  have key : ∀ t ∈ s, ∫ x in K, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q x).det ∂μ =
      ∫ x in K, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ Q' x).det ∂μ := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := hs t ht
    obtain ⟨h1, h2⟩ := hsmall t ht0 (ht1.trans_le (min_le_left _ _))
    obtain ⟨h1', h2'⟩ := hsmall' t ht0 (ht1.trans_le (min_le_right _ _))
    have hcompl : (fun x ↦ x + t • Q x) '' Kᶜ = (fun x ↦ x + t • Q' x) '' Kᶜ :=
      image_congr fun x hx ↦ by rw [heq hx]
    rw [image_compl_eq (bijective_add h1 (lipschitzWith_smul_comp hQ t)),
      image_compl_eq (bijective_add h1' (lipschitzWith_smul_comp hQ' t))] at hcompl
    rw [setIntegral_det_eq hQ h1 h2 hK.measurableSet,
      setIntegral_det_eq hQ' h1' h2' hK.measurableSet, compl_injective hcompl]
  have hsum : ∀ (R : E → E) (D : ℝ≥0), LipschitzWith D R →
      ∫ x in K, (fderiv ℝ R x).det ∂μ =
        ∑ t ∈ s, c t * ∫ x in K, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ R x).det ∂μ := by
    intro R D hR
    have hint : ∀ t ∈ s, Integrable
        (fun x ↦ c t * (ContinuousLinearMap.id ℝ E + t • fderiv ℝ R x).det) (μ.restrict K) := by
      intro t _
      refine Integrable.const_mul (integrableOn_comp_fderiv hR
        (G := fun p ↦ (ContinuousLinearMap.id ℝ E + t • p.1).det) ?_ hK) (c t)
      exact ContinuousLinearMap.continuous_det.comp
        (continuous_const.add (continuous_fst.const_smul t))
    have h1 : ∫ x in K, (fderiv ℝ R x).det ∂μ =
        ∫ x in K, ∑ t ∈ s, c t * (ContinuousLinearMap.id ℝ E + t • fderiv ℝ R x).det ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ hdet (fderiv ℝ R x))
    rw [h1, integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  rw [hsum Q C hQ, hsum Q' C' hQ']
  exact Finset.sum_congr rfl fun t ht ↦ by rw [key t ht]

end QuaternionicCayleyMERigidity.Lib.Taut.Stokes
