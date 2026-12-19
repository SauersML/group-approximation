/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Bary.Natural
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

/-!
# The Jacobian of a natural map

The derivative `D` of a natural map satisfies `K D = h C`, where `C` is bounded by the inequality of
Cauchy and Schwarz (`naturalDeriv_sq_le`). In an orthonormal basis this is the hypothesis of
`Det.JacobianBound`, and so `|det D| ≤ 1`, with an isometry in the case of equality
(`jacobianBound`). The inequality is due to G. Besson, G. Courtois and S. Gallot.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal Matrix

namespace HyperbolicLatticeCouplings.Lib.Taut.Bary

/-- The inequality of Cauchy and Schwarz for integrals. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (h1 : Integrable (fun x => f x ^ 2) μ) (h2 : Integrable (fun x => f x * g x) μ)
    (h3 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := fun t => by
    have i1 : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ :=
      (h1.const_mul _).add (h2.const_mul _)
    have e1 : (fun x => (t * f x + g x) ^ 2) =
        fun x => t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by
      funext x
      ring
    have e : ∫ x, (t * f x + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (t * t) +
        (2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
      rw [e1, integral_add i1 h3, integral_add (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun x => sq_nonneg _
  have h' := discrim_le_zero h
  rw [discrim] at h'
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Coordinates in an orthonormal basis -/

section Coordinates

variable {n : Type} [Fintype n] (b : OrthonormalBasis n ℝ V)

theorem coord_dotProduct (x y : V) :
    b.toBasis.equivFun x ⬝ᵥ b.toBasis.equivFun y = ⟪x, y⟫ := by
  rw [← b.sum_inner_mul_inner x y, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, b.coe_toBasis_repr_apply,
    b.coe_toBasis_repr_apply, b.repr_apply_apply, b.repr_apply_apply, real_inner_comm]

variable [DecidableEq n]

/-- The matrix of a linear map in an orthonormal basis. -/
noncomputable abbrev mat (A : V →L[ℝ] V) : Matrix n n ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (A : V →ₗ[ℝ] V)

theorem mat_mulVec (A : V →L[ℝ] V) (x : V) :
    mat b A *ᵥ b.toBasis.equivFun x = b.toBasis.equivFun (A x) :=
  LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (A : V →ₗ[ℝ] V) x

theorem dotProduct_mat (A : V →L[ℝ] V) (x y : n → ℝ) :
    x ⬝ᵥ mat b A *ᵥ y =
      ⟪b.toBasis.equivFun.symm x, A (b.toBasis.equivFun.symm y)⟫ := by
  rw [← coord_dotProduct b, ← mat_mulVec, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem mat_apply (A : V →L[ℝ] V) (i j : n) : mat b A i j = ⟪b i, A (b j)⟫ := by
  simp only [mat, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    b.coe_toBasis, ContinuousLinearMap.coe_coe]

theorem mat_isHermitian {A : V →L[ℝ] V} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) :
    (mat b A).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, mat_apply, mat_apply, ← hA, real_inner_comm]

/-- `Det.JacobianBound` for linear maps instead of matrices. -/
theorem jacobian_of_det (hdet : Det.JacobianBound.{0}) {δ : ℝ}
    {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Det.Bistochastic T) (hδ : 1 ≤ δ)
    (hN : δ + 2 ≤ Fintype.card n) {H K D : V →L[ℝ] V} (hH : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫)
    (hH0 : ∀ v, 0 ≤ ⟪H v, v⟫) (htr : LinearMap.trace ℝ V (H : V →ₗ[ℝ] V) = 1)
    (hH1 : ∀ v, v ≠ 0 → ⟪H v, v⟫ < ‖v‖ ^ 2) (hK : mat b K = Det.meanHess δ T (mat b H))
    (hCS : ∀ v u, ⟪K (D v), u⟫ ^ 2 ≤
      ((Fintype.card n : ℝ) + δ - 2) ^ 2 * (⟪H u, u⟫ * (‖v‖ ^ 2 / Fintype.card n))) :
    |D.det| ≤ 1 ∧ (|D.det| = 1 → ∀ v, ‖D v‖ = ‖v‖) := by
  set h : ℝ := (Fintype.card n : ℝ) + δ - 2 with hh
  have hpos : 0 < h := by linarith
  set C : V →L[ℝ] V := h⁻¹ • (K ∘L D) with hC
  have hCv : ∀ v, C v = h⁻¹ • K (D v) := fun v => rfl
  have e1 : (mat b H).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (mat_isHermitian b hH) fun x => ?_
    rw [star_trivial, dotProduct_mat, ← hH]
    exact hH0 _
  have e2 : (mat b H).trace = 1 := by
    rw [mat, ← LinearMap.trace_eq_matrix_trace, htr]
  have e3 : (1 - mat b H).PosDef := by
    have h1 : 1 - mat b H = mat b (ContinuousLinearMap.id ℝ V - H) := by
      rw [mat, mat, ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.coe_id,
        LinearMap.toMatrix_id]
    rw [h1]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (mat_isHermitian b fun v w => ?_) fun x hx => ?_
    · simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, hH]
    · rw [star_trivial, dotProduct_mat, sub_apply,
        ContinuousLinearMap.id_apply, inner_sub_right, ← hH, real_inner_self_eq_norm_sq]
      have h2 := hH1 (b.toBasis.equivFun.symm x)
        ((LinearEquiv.map_ne_zero_iff _).2 hx)
      linarith
  have e4 : Det.meanHess δ T (mat b H) * mat b D = h • mat b C := by
    rw [← hK, mat, mat, mat, ← LinearMap.toMatrix_comp, ← map_smul]
    congr 1
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, hCv]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have e5 : ∀ v w : n → ℝ, (w ⬝ᵥ mat b C *ᵥ v) ^ 2 ≤
      (w ⬝ᵥ mat b H *ᵥ w) * ((v ⬝ᵥ v) / Fintype.card n) := by
    intro v w
    have h1 := hCS (b.toBasis.equivFun.symm v) (b.toBasis.equivFun.symm w)
    have h2 : v ⬝ᵥ v = ‖b.toBasis.equivFun.symm v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← coord_dotProduct b, LinearEquiv.apply_symm_apply]
    rw [dotProduct_mat, dotProduct_mat, h2, hCv, real_inner_smul_right, real_inner_comm, ← hH,
      mul_pow, inv_pow]
    calc (h ^ 2)⁻¹ * ⟪K (D (b.toBasis.equivFun.symm v)), b.toBasis.equivFun.symm w⟫ ^ 2
        ≤ (h ^ 2)⁻¹ * (h ^ 2 * (⟪H (b.toBasis.equivFun.symm w), b.toBasis.equivFun.symm w⟫ *
          (‖b.toBasis.equivFun.symm v‖ ^ 2 / Fintype.card n))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  obtain ⟨r1, r2⟩ := hdet n T δ (mat b H) (mat b C) (mat b D) hT hδ hN e1 e2 e3 e4 e5
  have hdetD : (mat b D).det = D.det := LinearMap.det_toMatrix b.toBasis (D : V →ₗ[ℝ] V)
  rw [hdetD] at r1 r2
  refine ⟨r1, fun h1 v => ?_⟩
  have h2 := r2 h1
  have h3 : ‖D v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← coord_dotProduct b,
      ← coord_dotProduct b, ← mat_mulVec]
    calc (mat b D *ᵥ b.toBasis.equivFun v) ⬝ᵥ (mat b D *ᵥ b.toBasis.equivFun v)
        = b.toBasis.equivFun v ⬝ᵥ ((mat b D)ᵀ * mat b D) *ᵥ b.toBasis.equivFun v := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (b.toBasis.equivFun v),
            Matrix.vecMul_transpose]
      _ = _ := by rw [h2, Matrix.one_mulVec]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

end Coordinates

/-! ### The two quadratic forms of a measure -/

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem integrable_of_continuous {W : Type*} [NormedAddCommGroup W] {F : Boundary V → W}
    (hF : Continuous F) (μ : Measure (Boundary V)) [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun ξ => hC ξ (mem_univ _))

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_rankOne_bd : Continuous fun ξ : Boundary V => rankOne ℝ (ξ : V) (ξ : V) := by
  rw [continuous_clm_apply]
  intro y
  simp only [rankOne_apply]
  fun_prop

theorem inner_second (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v u : V) :
    ⟪second μ v, u⟫ = ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ * ⟪(ξ : V), u⟫ ∂μ := by
  have hi := integrable_of_continuous continuous_rankOne_bd μ
  rw [second, ContinuousLinearMap.integral_apply hi, real_inner_comm,
    ← integral_inner (hi.apply_continuousLinearMap v)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [rankOne_apply, real_inner_smul_right]
  rw [real_inner_comm u]

theorem second_symm (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v u : V) :
    ⟪second μ v, u⟫ = ⟪v, second μ u⟫ := by
  rw [real_inner_comm _ v, inner_second, inner_second]
  exact integral_congr_ae (ae_of_all _ fun ξ => mul_comm _ _)

theorem second_nonneg (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v : V) :
    0 ≤ ⟪second μ v, v⟫ := by
  rw [inner_second]
  exact integral_nonneg fun ξ => mul_self_nonneg _

theorem second_lt {μ : Measure (Boundary V)} [IsProbabilityMeasure μ] (hμ : SmallAtoms μ) {v : V}
    (hv0 : v ≠ 0) : ⟪second μ v, v⟫ < ‖v‖ ^ 2 := by
  have hn := norm_pos_iff.2 hv0
  have hne : ‖v‖ ≠ 0 := hn.ne'
  have hunit : ∀ {w : V}, ‖w‖ = 1 → ⟪second μ w, w⟫ < 1 := by
    intro w hw
    have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
    have hi : Integrable (fun ξ : Boundary V => ⟪(ξ : V), w⟫ * ⟪(ξ : V), w⟫) μ :=
      integrable_of_continuous (by fun_prop) μ
    have h1 : 0 < ∫ ξ : Boundary V, (1 - ⟪(ξ : V), w⟫ * ⟪(ξ : V), w⟫) ∂μ := by
      refine integral_pos_of_two hμ ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
        ⟨-w, mem_sphere_zero_iff_norm.2 hw'⟩ ((integrable_const _).sub hi) (fun ξ => ?_)
        fun ξ ha hb => ?_
      · have h2 := abs_real_inner_le_norm (ξ : V) w
        rw [norm_bd, hw, mul_one] at h2
        have h3 : ⟪(ξ : V), w⟫ ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) h2
        nlinarith
      · have h2 := inner_sq_lt_one (ξ := ξ) hw (fun h => ha (Subtype.ext h))
          fun h => hb (Subtype.ext h)
        nlinarith
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      ← inner_second] at h1
    linarith
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 := hunit h1
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h2
  have h3 : ⟪second μ v, v⟫ = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪second μ v, v⟫)) := by
    field_simp
  rw [h3]
  exact mul_lt_of_lt_one_right (pow_pos hn 2) h2

omit [BorelSpace V] in
/-- Linear functionals commute with the integral. -/
theorem linear_integral (l : (V →L[ℝ] V) →ₗ[ℝ] ℝ) {F : Boundary V → V →L[ℝ] V}
    {μ : Measure (Boundary V)} (hF : Integrable F μ) : l (∫ ξ, F ξ ∂μ) = ∫ ξ, l (F ξ) ∂μ :=
  ((LinearMap.toContinuousLinearMap l).integral_comp_comm hF).symm

theorem trace_second (μ : Measure (Boundary V)) [IsProbabilityMeasure μ] :
    LinearMap.trace ℝ V (second μ : V →ₗ[ℝ] V) = 1 := by
  have h1 := linear_integral ((LinearMap.trace ℝ V) ∘ₗ ContinuousLinearMap.coeLM ℝ)
    (integrable_of_continuous continuous_rankOne_bd μ)
  have h2 : ∀ ξ : Boundary V, ((LinearMap.trace ℝ V) ∘ₗ ContinuousLinearMap.coeLM ℝ)
      (rankOne ℝ (ξ : V) (ξ : V)) = 1 := fun ξ => by
    have h3 := trace_rankOne (𝕜 := ℝ) (ξ : V) (ξ : V)
    rw [real_inner_self_eq_norm_sq, norm_bd, one_pow] at h3
    exact h3
  simp only [h2, integral_const, probReal_univ, one_smul] at h1
  exact h1

namespace Lines

variable {L : Lines V}

/-- The mean of the Hessians is a linear function of the quadratic form `second μ`. -/
theorem mat_hess {n : Type} [Fintype n] [DecidableEq n] {b : OrthonormalBasis n ℝ V} {δ : ℝ}
    {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hlin : L.IsLinear δ b T) (μ : Measure (Boundary V))
    [IsProbabilityMeasure μ] : mat b (L.hess μ) = Det.meanHess δ T (mat b (second μ)) := by
  ext i j
  set M : (V →L[ℝ] V) →ₗ[ℝ] Matrix n n ℝ :=
    (LinearMap.toMatrix b.toBasis b.toBasis).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ with hM
  set l₁ : (V →L[ℝ] V) →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j ∘ₗ M with hl₁
  set l₂ : (V →L[ℝ] V) →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j ∘ₗ ((δ - 1) • T) ∘ₗ M with hl₂
  have hR := integrable_of_continuous (V := V) continuous_rankOne_bd μ
  have h1 : ∀ ξ : Boundary V, l₁ (L.hessAt ξ 0) = l₁ (ContinuousLinearMap.id ℝ V) +
      (l₂ - l₁) (rankOne ℝ (ξ : V) (ξ : V)) := fun ξ => by
    have h2 : l₂ (rankOne ℝ (ξ : V) (ξ : V)) =
        l₁ (L.proj ξ) - l₁ (rankOne ℝ (ξ : V) (ξ : V)) :=
      congrFun (congrFun (hlin.map_rankOne ξ) i) j
    rw [hessAt_zero, map_add, map_sub, map_smul, LinearMap.sub_apply, h2, smul_eq_mul]
    ring
  have hR' : Integrable (fun ξ : Boundary V => (l₂ - l₁) (rankOne ℝ (ξ : V) (ξ : V))) μ :=
    (LinearMap.toContinuousLinearMap (l₂ - l₁)).integrable_comp hR
  have h3 : l₁ (L.hess μ) = l₁ (ContinuousLinearMap.id ℝ V) + (l₂ - l₁) (second μ) := by
    rw [hess_eq, linear_integral l₁ (L.integrable_hessAt μ), second, linear_integral (l₂ - l₁) hR]
    simp only [h1]
    rw [integral_add (integrable_const _) hR', integral_const, probReal_univ, one_smul]
  have h4 : l₁ (ContinuousLinearMap.id ℝ V) = (1 : Matrix n n ℝ) i j :=
    congrFun (congrFun (LinearMap.toMatrix_id b.toBasis) i) j
  have h5 : mat b (L.hess μ) i j = l₁ (L.hess μ) := rfl
  have h6 : Det.meanHess δ T (mat b (second μ)) i j =
      (1 : Matrix n n ℝ) i j - l₁ (second μ) + l₂ (second μ) := rfl
  rw [h5, h6, h3, h4, LinearMap.sub_apply]
  ring

variable {ν : Measure (Boundary V)} {h : ℝ}

/-- The derivative of a natural map, estimated by the inequality of Cauchy and Schwarz. -/
theorem naturalDeriv_sq_le (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Φ : Boundary V → Boundary V} (hΦ : Admissible ν Φ) {y : V} (hy : y ∈ ball (0 : V) 1)
    {g k : L.Motion} (hg : g.toFun y = 0) (hk : k.toFun (L.natural ν h Φ y) = 0) (v u : V) :
    ⟪L.hess (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) (L.naturalDeriv ν h Φ g k v), u⟫ ^ 2 ≤
      h ^ 2 * (⟪second (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) u, u⟫ *
        (‖v‖ ^ 2 / Module.finrank ℝ V)) := by
  haveI := hν.prob
  have hΨ := hΦ.conj hν g k
  set Ψ : Boundary V → Boundary V := k.bd ∘ Φ ∘ g.bd.symm with hΨdef
  have hform : ⟪L.hess (ν.map Ψ) (L.naturalDeriv ν h Φ g k v), u⟫ =
      h * ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ * ⟪(Ψ ξ : V), u⟫ ∂ν :=
    naturalDerivative hL ν h Φ hν hΦ y hy g k hg hk v u
  have hc : ∀ w : V, Continuous fun η : Boundary V => ⟪(η : V), w⟫ := fun w => by fun_prop
  have hbd : ∀ (η : Boundary V) (w : V), |⟪(η : V), w⟫| ≤ ‖w‖ := fun η w => by
    have h1 := abs_real_inner_le_norm (η : V) w
    rwa [norm_bd, one_mul] at h1
  have hmeas : AEStronglyMeasurable (fun ξ : Boundary V => ⟪(Ψ ξ : V), u⟫) ν :=
    ((hc u).measurable.comp hΨ.measurable).aestronglyMeasurable
  have i1 : Integrable (fun ξ : Boundary V => ⟪(ξ : V), v⟫ ^ 2) ν :=
    integrable_of_continuous ((hc v).pow 2) ν
  have i2 : Integrable (fun ξ : Boundary V => ⟪(ξ : V), v⟫ * ⟪(Ψ ξ : V), u⟫) ν := by
    refine Integrable.of_bound ((hc v).aestronglyMeasurable.mul hmeas) (‖v‖ * ‖u‖)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hbd _ _) (hbd _ _) (norm_nonneg _) (norm_nonneg _)
  have i3 : Integrable (fun ξ : Boundary V => ⟪(Ψ ξ : V), u⟫ ^ 2) ν := by
    refine Integrable.of_bound (hmeas.pow 2) (‖u‖ ^ 2) (ae_of_all _ fun ξ => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd _ _) 2
  have hsec : ⟪second (ν.map Ψ) u, u⟫ = ∫ ξ : Boundary V, ⟪(Ψ ξ : V), u⟫ ^ 2 ∂ν := by
    have hcu : Continuous fun η : Boundary V => ⟪(η : V), u⟫ * ⟪(η : V), u⟫ := (hc u).mul (hc u)
    rw [inner_second, integral_map hΨ.measurable.aemeasurable hcu.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ξ => (sq _).symm)
  have hcs := sq_integral_mul_le i1 i2 i3
  rw [hν.moment, ← hsec] at hcs
  rw [hform, mul_pow]
  refine mul_le_mul_of_nonneg_left (hcs.trans (le_of_eq (mul_comm _ _))) (sq_nonneg _)

/-- Lemma 3: a natural map does not increase volume, and where it preserves volume its derivative
is an isometry. -/
theorem jacobianBound (hdet : Det.JacobianBound.{0}) (hL : L.Homogeneous) {n : Type} [Fintype n]
    [DecidableEq n] {b : OrthonormalBasis n ℝ V} {δ : ℝ} {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ}
    (hlin : L.IsLinear δ b T) : L.JacobianBound ((Fintype.card n : ℝ) + δ - 2) := by
  intro ν Φ hν hΦ y hy g k hg hk
  haveI := hν.prob
  have hΨ := hΦ.conj hν g k
  haveI : IsProbabilityMeasure (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) :=
    Measure.isProbabilityMeasure_map hΨ.measurable.aemeasurable
  have hs : SmallAtoms (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) :=
    SmallAtoms.of_noAtoms (IsProbabilityMeasure.ne_zero _)
      (hΨ.map_singleton Measure.AbsolutelyContinuous.rfl)
  have hcard : (Module.finrank ℝ V : ℝ) = Fintype.card n := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  refine jacobian_of_det b hdet hlin.bistochastic hlin.one_le hlin.add_two_le
    (second_symm (ν.map (k.bd ∘ Φ ∘ g.bd.symm))) (second_nonneg _) (trace_second _)
    (fun v hv => second_lt hs hv) (mat_hess hlin _) fun v u => ?_
  have h1 := naturalDeriv_sq_le hL hν hΦ hy hg hk v u
  rwa [hcard] at h1

end Lines

end HyperbolicLatticeCouplings.Lib.Taut.Bary
