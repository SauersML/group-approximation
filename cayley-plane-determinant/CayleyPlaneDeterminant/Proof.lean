/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyPlaneDeterminant.Octonion
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The determinant inequality

`Ĥ = L H` for a linear map `L` of operators, and `T A = (L A - A)/7` takes positive operators to
positive ones, fixes the identity and preserves the trace. Such a map does not lower the
determinant.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped Quaternion RealInnerProductSpace

namespace CayleyPlaneDeterminant

lemma finrank_oct : Module.finrank ℝ Octonion = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × ℍ[ℝ])).finrank_eq, Module.finrank_prod,
    Quaternion.finrank_eq_four]

noncomputable def ob : OrthonormalBasis (Fin 8) ℝ Octonion :=
  (stdOrthonormalBasis ℝ Octonion).reindex (finCongr finrank_oct)

noncomputable def tb : OrthonormalBasis (Fin 8 ⊕ Fin 8) ℝ Tangent := ob.prod ob

lemma tb_inl (i : Fin 8) : tb (Sum.inl i) = WithLp.toLp 2 (ob i, 0) := by
  simp [tb, OrthonormalBasis.prod_apply]

lemma tb_inr (i : Fin 8) : tb (Sum.inr i) = WithLp.toLp 2 (0, ob i) := by
  simp [tb, OrthonormalBasis.prod_apply]

lemma norm_ob (i : Fin 8) : ‖ob i‖ = 1 := ob.orthonormal.1 i

/-- The orthogonal projection to the line of a unit vector, `x ↦ ⟪u, x⟫ u`. -/
noncomputable def outer (u : Tangent) : Tangent →L[ℝ] Tangent := (innerSL ℝ u).smulRight u

@[simp] lemma outer_apply (u x : Tangent) : outer u x = ⟪u, x⟫ • u := rfl

/-- The linear map of operators that takes `outer u` to the projection onto the Cayley line. -/
noncomputable def lift : (Tangent →L[ℝ] Tangent) →ₗ[ℝ] (Tangent →L[ℝ] Tangent) where
  toFun A := ∑ i, qB (tb i) (A (tb i))
  map_add' A A' := by simp [Finset.sum_add_distrib]
  map_smul' r A := by simp [Finset.smul_sum]

lemma lift_apply (A : Tangent →L[ℝ] Tangent) : lift A = ∑ i, qB (tb i) (A (tb i)) := rfl

lemma lift_outer (u : Tangent) : lift (outer u) = qB u u := by
  conv_rhs => arg 1; arg 2; rw [← tb.sum_repr' u]
  rw [lift_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [outer_apply, map_smul, map_smul, LinearMap.smul_apply, real_inner_comm]

lemma lift_one : lift 1 = (8 : ℝ) • 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have h1 : ∀ i, qB (tb (Sum.inl i)) (tb (Sum.inl i)) x = WithLp.toLp 2 (x.fst, 0) := by
    intro i
    rw [qB_apply, qX_apply, tb_inl]
    apply tan_ext <;> simp [norm_ob]
  have h2 : ∀ i, qB (tb (Sum.inr i)) (tb (Sum.inr i)) x = WithLp.toLp 2 (0, x.snd) := by
    intro i
    rw [qB_apply, qX_apply, tb_inr]
    apply tan_ext <;> simp [norm_ob]
  have h3 : x = WithLp.toLp 2 (x.fst, 0) + WithLp.toLp 2 (0, x.snd) := by
    apply tan_ext <;> simp
  rw [lift_apply, sum_apply, Fintype.sum_sum_type]
  change ∑ i, qB (tb (Sum.inl i)) (tb (Sum.inl i)) x
    + ∑ i, qB (tb (Sum.inr i)) (tb (Sum.inr i)) x = (8 : ℝ) • x
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_const, Finset.sum_const, ← smul_add, ← h3, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- `T A = (L A - A)/7`. -/
noncomputable def mix : (Tangent →L[ℝ] Tangent) →ₗ[ℝ] (Tangent →L[ℝ] Tangent) :=
  (1 / (8 - 1) : ℝ) • (lift - LinearMap.id)

lemma mix_apply (A : Tangent →L[ℝ] Tangent) : mix A = (1 / (8 - 1) : ℝ) • (lift A - A) := rfl

lemma mix_one : mix 1 = 1 := by
  rw [mix_apply, lift_one]
  match_scalars
  norm_num

lemma mix_outer (u x : Tangent) (hu : ‖u‖ = 1) :
    mix (outer u) x =
      (1 / (8 - 1) : ℝ) • ((cayleyLine u).starProjection x - ⟪u, x⟫ • u) := by
  rw [mix_apply, lift_outer, starProjection_cayleyLine u hu]
  rfl

lemma mem_cayleyLine (u : Tangent) (hu : ‖u‖ = 1) : u ∈ cayleyLine u := by
  have h : (cayleyLine u).starProjection u = u := by
    rw [starProjection_cayleyLine u hu, qB_apply, qX_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have hab : ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 = 1 := by rw [← norm_sq_tan, hu, one_pow]
    apply tan_ext
    · change ‖u.fst‖ ^ 2 • u.fst + mul u.snd (mul (conj u.snd) u.fst) = u.fst
      rw [mul_conj_cancel_left, ← add_smul, hab, one_smul]
    · change mul u.fst (mul (conj u.fst) u.snd) + ‖u.snd‖ ^ 2 • u.snd = u.snd
      rw [mul_conj_cancel_left, ← add_smul, hab, one_smul]
  have hmem := (cayleyLine u).starProjection_apply_mem u
  rwa [h] at hmem

lemma mix_outer_nonneg (u x : Tangent) (hu : ‖u‖ = 1) : 0 ≤ ⟪x, mix (outer u) x⟫ := by
  rw [mix_outer u x hu, inner_smul_right, inner_sub_right, inner_smul_right]
  refine mul_nonneg (by norm_num) (sub_nonneg.2 ?_)
  set K := cayleyLine u
  have h1 : ⟪x, K.starProjection x⟫ = ‖K.starProjection x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, K.inner_starProjection_left_eq_right,
      K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem x)]
  have h2 : ⟪u, x⟫ = ⟪u, K.starProjection x⟫ := by
    rw [← K.inner_starProjection_left_eq_right,
      K.starProjection_eq_self_iff.2 (mem_cayleyLine u hu)]
  have h3 : |⟪u, x⟫| ≤ ‖K.starProjection x‖ := by
    rw [h2]
    simpa [hu] using abs_real_inner_le_norm u (K.starProjection x)
  rw [h1, real_inner_comm u x, ← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h3 2

lemma mix_outer_symm (u x y : Tangent) (hu : ‖u‖ = 1) :
    ⟪mix (outer u) x, y⟫ = ⟪x, mix (outer u) y⟫ := by
  rw [mix_outer u x hu, mix_outer u y hu, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right,
    (cayleyLine u).inner_starProjection_left_eq_right]
  simp only [conj_trivial]
  rw [real_inner_comm u x]
  ring

lemma trace_mix_outer (u : Tangent) (hu : ‖u‖ = 1) : ∑ i, ⟪tb i, mix (outer u) (tb i)⟫ = 1 := by
  have h1 : ∀ i, ⟪tb (Sum.inl i), qB u u (tb (Sum.inl i))⟫ = ‖u.fst‖ ^ 2 := by
    intro i
    rw [qB_apply, qX_apply, tb_inl, WithLp.prod_inner_apply]
    simp [inner_smul_right, norm_ob]
  have h2 : ∀ i, ⟪tb (Sum.inr i), qB u u (tb (Sum.inr i))⟫ = ‖u.snd‖ ^ 2 := by
    intro i
    rw [qB_apply, qX_apply, tb_inr, WithLp.prod_inner_apply]
    simp [inner_smul_right, norm_ob]
  have h3 : ∑ i, ⟪tb i, qB u u (tb i)⟫ = 8 := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => h1 i,
      Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, Finset.sum_const, ← smul_add,
      ← norm_sq_tan, hu]
    simp
  have h4 : ∑ i, ⟪tb i, outer u (tb i)⟫ = 1 := by
    have h := tb.sum_inner_mul_inner u u
    rw [real_inner_self_eq_norm_sq, hu, one_pow] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [outer_apply, inner_smul_right]
  have h5 : ∀ i, ⟪tb i, mix (outer u) (tb i)⟫ =
      (1 / (8 - 1) : ℝ) * (⟪tb i, qB u u (tb i)⟫ - ⟪tb i, outer u (tb i)⟫) := by
    intro i
    rw [mix_apply, lift_outer, ← inner_sub_right, ← inner_smul_right]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h5 i, ← Finset.mul_sum, Finset.sum_sub_distrib, h3, h4]
  norm_num

/-- `T` does not lower the determinant of a positive operator. -/
theorem det_le_det_mix (H : Tangent →L[ℝ] Tangent)
    (hs : (H : Tangent →ₗ[ℝ] Tangent).IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, H x⟫) :
    H.det ≤ (mix H).det := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ Tangent = n := ⟨_, rfl⟩
  set e := hs.eigenvectorBasis hn with he
  set l := hs.eigenvalues hn with hl
  have hHe : ∀ i, H (e i) = l i • e i := fun i => by
    exact hs.apply_eigenvectorBasis hn i
  have hen : ∀ i, ‖e i‖ = 1 := e.orthonormal.1
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have h := hp (e i)
    rwa [hHe, inner_smul_right, real_inner_self_eq_norm_sq, hen, one_pow, mul_one] at h
  have hdec : H = ∑ i, l i • outer (e i) := by
    apply ContinuousLinearMap.ext
    intro x
    conv_lhs => rw [← e.sum_repr' x]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hHe, smul_apply, outer_apply, smul_comm]
  have hid : ∑ i, outer (e i) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact e.sum_repr' x
  have hmix : mix H = ∑ i, l i • mix (outer (e i)) := by
    conv_lhs => rw [hdec]
    simp [map_sum]
  have hs' : (mix H : Tangent →ₗ[ℝ] Tangent).IsSymmetric := by
    intro x y
    change ⟪mix H x, y⟫ = ⟪x, mix H y⟫
    rw [hmix, sum_apply, sum_apply, sum_inner,
      inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, smul_apply, inner_smul_left,
      inner_smul_right, mix_outer_symm _ _ _ (hen i), conj_trivial]
  set f := hs'.eigenvectorBasis hn with hf
  set m := hs'.eigenvalues hn with hm
  have hfn : ∀ j, ‖f j‖ = 1 := f.orthonormal.1
  have hMf : ∀ j, mix H (f j) = m j • f j := fun j => by
    exact hs'.apply_eigenvectorBasis hn j
  set M : Fin n → Fin n → ℝ := fun i j => ⟪f j, mix (outer (e i)) (f j)⟫ with hM
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j => mix_outer_nonneg _ _ (hen i)
  have hmM : ∀ j, m j = ∑ i, M i j * l i := fun j => by
    have h : ⟪f j, mix H (f j)⟫ = m j := by
      rw [hMf, inner_smul_right, real_inner_self_eq_norm_sq, hfn, one_pow, mul_one]
    rw [← h, hmix, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, inner_smul_right, mul_comm]
  have hcol : ∀ j, ∑ i, M i j = 1 := fun j => by
    have h : mix (∑ i, outer (e i)) = ∑ i, mix (outer (e i)) := map_sum _ _ _
    rw [hid, mix_one] at h
    have h' := congrArg (fun A : Tangent →L[ℝ] Tangent => ⟪f j, A (f j)⟫) h
    simp only [sum_apply, inner_sum] at h'
    rw [show (1 : Tangent →L[ℝ] Tangent) (f j) = f j from rfl, real_inner_self_eq_norm_sq,
      hfn, one_pow] at h'
    exact h'.symm
  have hrow : ∀ i, ∑ j, M i j = 1 := fun i => by
    have h1 := (mix (outer (e i)) : Tangent →ₗ[ℝ] Tangent).trace_eq_sum_inner f
    have h2 := (mix (outer (e i)) : Tangent →ₗ[ℝ] Tangent).trace_eq_sum_inner tb
    have h3 := h1.symm.trans h2
    exact h3.trans (trace_mix_outer _ (hen i))
  have hdetH : H.det = ∏ i, l i := by
    simpa using hs.det_eq_prod_eigenvalues hn
  have hdetM : (mix H).det = ∏ j, m j := by
    simpa using hs'.det_eq_prod_eigenvalues hn
  rw [hdetH, hdetM]
  calc ∏ i, l i = ∏ i, ∏ j, l i ^ M i j := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_sum_of_nonneg (hl0 i) (fun j _ => hM0 i j), hrow, Real.rpow_one]
    _ = ∏ j, ∏ i, l i ^ M i j := Finset.prod_comm
    _ ≤ ∏ j, m j := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
        · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hl0 i) _
        · rw [hmM]
          exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun i _ => hM0 i j) (hcol j)
            (fun i _ => hl0 i)

/-! ### The averages -/

variable {Ω : Type*} [MeasurableSpace Ω]

lemma continuous_outer : Continuous outer := by
  refine continuous_clm_apply.2 fun x => ?_
  simp only [outer_apply]
  fun_prop

lemma norm_outer_le (u : Tangent) (hu : ‖u‖ = 1) : ‖outer u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [outer_apply, norm_smul, hu, mul_one, one_mul]
  simpa [hu] using norm_inner_le_norm (𝕜 := ℝ) u x

/-! Integrability of operators is used through two lemmas for a general normed space `E`: on the
concrete type the instance search does not find the norm of the operators. -/

lemma integral_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → E →L[ℝ] E} (hm : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ θ ∂μ, ‖f θ‖ ≤ 1) (y : E) :
    (∫ θ, f θ ∂μ) y = ∫ θ, f θ y ∂μ ∧ Integrable (fun θ => f θ y) μ := by
  have hi : Integrable f μ := ⟨hm, HasFiniteIntegral.of_bounded (C := 1) hb⟩
  exact ⟨ContinuousLinearMap.integral_apply hi y, hi.apply_continuousLinearMap y⟩

lemma integral_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → E →L[ℝ] E}
    (hm : AEStronglyMeasurable f μ) (hb : ∀ᵐ θ ∂μ, ‖f θ‖ ≤ 1)
    (L : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E)) :
    ∫ θ, L (f θ) ∂μ = L (∫ θ, f θ ∂μ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : Integrable f μ := ⟨hm, HasFiniteIntegral.of_bounded (C := 1) hb⟩
  exact L.toContinuousLinearMap.integral_comp_comm hi

lemma lineAverage_eq (μ : Measure Ω) (w : Ω → Tangent) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    lineAverage μ w = ∫ θ, outer (w θ) ∂μ := by
  refine integral_congr_ae (hunit.mono fun θ h => ?_)
  apply ContinuousLinearMap.ext
  intro x
  exact Submodule.starProjection_unit_singleton ℝ h x

lemma average_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent)
    (hw : AEStronglyMeasurable w μ) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    (1 / (8 - 1) : ℝ) • (cayleyAverage μ w - lineAverage μ w) = mix (lineAverage μ w) := by
  have h : cayleyAverage μ w = lift (lineAverage μ w) := by
    have h1 : cayleyAverage μ w = ∫ θ, lift (outer (w θ)) ∂μ := by
      refine integral_congr_ae (hunit.mono fun θ h => ?_)
      change (cayleyLine (w θ)).starProjection = lift (outer (w θ))
      rw [lift_outer, starProjection_cayleyLine _ h]
    have h2 := integral_clm_comp μ (continuous_outer.comp_aestronglyMeasurable hw)
      (hunit.mono fun _ h => norm_outer_le _ h) lift
    rw [h1, lineAverage_eq μ w hunit]
    exact h2
  rw [h, mix_apply]

lemma inner_lineAverage (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent)
    (hw : AEStronglyMeasurable w μ) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) (x y : Tangent) :
    ⟪x, lineAverage μ w y⟫ = ∫ θ, ⟪x, w θ⟫ * ⟪w θ, y⟫ ∂μ := by
  have h := integral_clm_apply μ (continuous_outer.comp_aestronglyMeasurable hw)
    (hunit.mono fun _ h => norm_outer_le _ h) y
  have h1 : lineAverage μ w y = ∫ θ, outer (w θ) y ∂μ := by
    rw [lineAverage_eq μ w hunit]
    exact h.1
  have h2 : Integrable (fun θ => outer (w θ) y) μ := h.2
  rw [h1]
  refine ((innerSL ℝ x).integral_comp_comm h2).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  change ⟪x, outer (w θ) y⟫ = ⟪x, w θ⟫ * ⟪w θ, y⟫
  rw [outer_apply, inner_smul_right, mul_comm]

lemma isSymmetric_lineAverage (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent)
    (hw : AEStronglyMeasurable w μ) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    (lineAverage μ w : Tangent →ₗ[ℝ] Tangent).IsSymmetric := by
  intro x y
  change ⟪lineAverage μ w x, y⟫ = ⟪x, lineAverage μ w y⟫
  rw [real_inner_comm, inner_lineAverage μ w hw hunit, inner_lineAverage μ w hw hunit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  change ⟪y, w θ⟫ * ⟪w θ, x⟫ = ⟪x, w θ⟫ * ⟪w θ, y⟫
  rw [real_inner_comm y, real_inner_comm x (w θ), mul_comm]

lemma lineAverage_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent)
    (hw : AEStronglyMeasurable w μ) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) (x : Tangent) :
    0 ≤ ⟪x, lineAverage μ w x⟫ := by
  rw [inner_lineAverage μ w hw hunit]
  refine integral_nonneg fun θ => ?_
  change 0 ≤ ⟪x, w θ⟫ * ⟪w θ, x⟫
  rw [real_inner_comm x (w θ)]
  exact mul_self_nonneg _

end CayleyPlaneDeterminant
