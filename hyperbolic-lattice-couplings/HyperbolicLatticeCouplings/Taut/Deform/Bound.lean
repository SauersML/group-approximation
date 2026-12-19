/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Deform.Statement
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The bound of the minors is the same at all times

The derivative of the deformation is `K⁻¹ (B₁ + B₂ dS)`, where `B₁` and `B₂` are bounded by the
square root of `H`, by the inequality of Cauchy and Schwarz. So the minors of order `k ≥ 3` of the
deformation are bounded by the minors of `S`, with a constant that depends only on `k` and on the
volume entropy.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Deform

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B]

theorem integrable_of_bounded {μ : Measure B} [IsFiniteMeasure μ] {f : B → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ b, |f b| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

theorem measurable_inner_left {a : B → E} (ha : Measurable a) (w : E) :
    Measurable fun b => ⟪a b, w⟫ :=
  ha.inner measurable_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_inner_le {a : E} (ha : ‖a‖ ≤ 1) (w : E) : |⟪a, w⟫| ≤ ‖w‖ :=
  (abs_real_inner_le_norm a w).trans (mul_le_of_le_one_left (norm_nonneg w) ha)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_inner_mul_le {a g : E} (ha : ‖a‖ ≤ 1) (hg : ‖g‖ ≤ 1) (v w : E) :
    |⟪a, w⟫ * ⟪g, v⟫| ≤ ‖w‖ * ‖v‖ := by
  rw [abs_mul]
  exact mul_le_mul (abs_inner_le ha w) (abs_inner_le hg v) (abs_nonneg _) (norm_nonneg _)

theorem integrable_inner_mul (μ : Measure B) [IsFiniteMeasure μ] {a g : B → E}
    (ha : Measurable a) (hg : Measurable g) (ha1 : ∀ b, ‖a b‖ ≤ 1) (hg1 : ∀ b, ‖g b‖ ≤ 1)
    (v w : E) : Integrable (fun b => ⟪a b, w⟫ * ⟪g b, v⟫) μ :=
  integrable_of_bounded ((measurable_inner_left ha w).mul (measurable_inner_left hg v))
    fun b => abs_inner_mul_le (ha1 b) (hg1 b) v w

theorem integrable_inner_sq (μ : Measure B) [IsFiniteMeasure μ] {a : B → E}
    (ha : Measurable a) (ha1 : ∀ b, ‖a b‖ ≤ 1) (w : E) :
    Integrable (fun b => ⟪a b, w⟫ ^ 2) μ := by
  have h := integrable_inner_mul μ ha ha ha1 ha1 w w
  simpa only [sq] using h

/-- The inequality of Cauchy and Schwarz for an integral. -/
theorem sq_integral_mul_le {μ : Measure B} {f g : B → ℝ}
    (hf : Integrable (fun b => f b ^ 2) μ) (hg : Integrable (fun b => g b ^ 2) μ)
    (hfg : Integrable (fun b => f b * g b) μ) :
    (∫ b, f b * g b ∂μ) ^ 2 ≤ (∫ b, f b ^ 2 ∂μ) * ∫ b, g b ^ 2 ∂μ := by
  have h : ∀ x : ℝ, 0 ≤ (∫ b, f b ^ 2 ∂μ) * (x * x) + (2 * ∫ b, f b * g b ∂μ) * x +
      ∫ b, g b ^ 2 ∂μ := by
    intro x
    have h2 : (fun b => (x * f b + g b) ^ 2) =
        fun b => x * x * f b ^ 2 + 2 * x * (f b * g b) + g b ^ 2 := by
      funext b
      ring
    have h3 : Integrable (fun b => x * x * f b ^ 2 + 2 * x * (f b * g b)) μ :=
      (hf.const_mul _).add (hfg.const_mul _)
    have h1 : (∫ b, f b ^ 2 ∂μ) * (x * x) + (2 * ∫ b, f b * g b ∂μ) * x + ∫ b, g b ^ 2 ∂μ =
        ∫ b, (x * f b + g b) ^ 2 ∂μ := by
      rw [h2, integral_add h3 hg, integral_add (hf.const_mul _) (hfg.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [h1]
    exact integral_nonneg fun _ => sq_nonneg _
  have h4 := discrim_le_zero h
  rw [discrim] at h4
  nlinarith [h4]

/-- The bilinear form `∫ ⟪a, w⟫ ⟪g, v⟫` comes from a linear map. -/
theorem exists_operator (μ : Measure B) [IsFiniteMeasure μ] {a g : B → E}
    (ha : Measurable a) (hg : Measurable g) (ha1 : ∀ b, ‖a b‖ ≤ 1) (hg1 : ∀ b, ‖g b‖ ≤ 1) :
    ∃ T : Lin E, ∀ v w, ⟪T v, w⟫ = ∫ b, ⟪a b, w⟫ * ⟪g b, v⟫ ∂μ := by
  have hi : ∀ v, Integrable (fun b => ⟪g b, v⟫ • a b) μ := fun v =>
    Integrable.of_bound ((measurable_inner_left hg v).smul ha).aestronglyMeasurable ‖v‖
      (Filter.Eventually.of_forall fun b => by
        rw [norm_smul, Real.norm_eq_abs]
        calc |⟪g b, v⟫| * ‖a b‖ ≤ ‖v‖ * 1 :=
              mul_le_mul (abs_inner_le (hg1 b) v) (ha1 b) (norm_nonneg _) (norm_nonneg _)
          _ = ‖v‖ := mul_one _)
  let T₀ : E →ₗ[ℝ] E :=
    { toFun := fun v => ∫ b, ⟪g b, v⟫ • a b ∂μ
      map_add' := fun v v' => by
        simp only [inner_add_right, add_smul]
        exact integral_add (hi v) (hi v')
      map_smul' := fun c _ => by
        simp only [real_inner_smul_right, mul_smul, RingHom.id_apply]
        exact integral_smul c _ }
  refine ⟨LinearMap.toContinuousLinearMap T₀, fun v w => ?_⟩
  have h1 : (LinearMap.toContinuousLinearMap T₀) v = ∫ b, ⟪g b, v⟫ • a b ∂μ := rfl
  rw [h1, real_inner_comm, ← integral_inner (hi v) w]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  change ⟪w, ⟪g b, v⟫ • a b⟫ = _
  rw [real_inner_smul_right, real_inner_comm (a b) w, mul_comm]

end Integral

section Mix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B] (𝓗 : Space E B)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mix_prob {Ψ : B → B} (hΨ : Measurable Ψ) (p : ℝ × E × E) :
    IsProbabilityMeasure (mix 𝓗 Ψ p) := by
  haveI := 𝓗.prob p.2.1
  haveI := 𝓗.prob p.2.2
  haveI : IsProbabilityMeasure ((𝓗.ν p.2.2).map Ψ) :=
    Measure.isProbabilityMeasure_map hΨ.aemeasurable
  constructor
  rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    Real.cos_sq_add_sin_sq, ENNReal.ofReal_one]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mix_noAtoms {Ψ : B → B} (hΨa : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ))
    (p : ℝ × E × E) : NullSingletonClass (mix 𝓗 Ψ p) := by
  haveI := 𝓗.noAtoms p.2.1
  haveI := hΨa p.2.2
  constructor
  intro b
  rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_singleton,
    measure_singleton, smul_zero, smul_zero, add_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The integral over a mixed measure. -/
theorem integral_mix {Ψ : B → B} (hΨ : Measurable Ψ) (p : ℝ × E × E) {f : B → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ b, |f b| ≤ C) :
    ∫ b, f b ∂mix 𝓗 Ψ p = Real.cos p.1 ^ 2 * ∫ b, f b ∂𝓗.ν p.2.1 +
      Real.sin p.1 ^ 2 * ∫ b, f (Ψ b) ∂𝓗.ν p.2.2 := by
  haveI := 𝓗.prob p.2.1
  haveI := 𝓗.prob p.2.2
  haveI : IsProbabilityMeasure ((𝓗.ν p.2.2).map Ψ) :=
    Measure.isProbabilityMeasure_map hΨ.aemeasurable
  have h1 : Integrable f (𝓗.ν p.2.1) := integrable_of_bounded hf hC
  have h2 : Integrable f ((𝓗.ν p.2.2).map Ψ) := integrable_of_bounded hf hC
  rw [mix, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_map hΨ.aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, smul_eq_mul]

theorem weighted_form_bound {c h A A' X V R : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hX : X ^ 2 ≤ A * A')
    (hA : 0 ≤ A) (hE : A' ≤ V) (hV : 0 ≤ V) (hR : c * A ≤ R) :
    (c * h * X) ^ 2 ≤ h ^ 2 * V * R := by
  have h1 : X ^ 2 ≤ A * V := hX.trans (mul_le_mul_of_nonneg_left hE hA)
  have h2 : c * X ^ 2 ≤ c * (A * V) := mul_le_mul_of_nonneg_left h1 hc0
  have h3 : c * (c * X ^ 2) ≤ 1 * (c * (A * V)) :=
    mul_le_mul hc1 h2 (mul_nonneg hc0 (sq_nonneg X)) zero_le_one
  have h4 : c * A * V ≤ R * V := mul_le_mul_of_nonneg_right hR hV
  calc (c * h * X) ^ 2 = h ^ 2 * (c * (c * X ^ 2)) := by ring
    _ ≤ h ^ 2 * (R * V) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (sq_nonneg h)
        rw [one_mul, ← mul_assoc]
        exact h4
    _ = h ^ 2 * V * R := by ring

theorem integral_inner_sq_le (μ : Measure B) [IsProbabilityMeasure μ] {g : B → E}
    (hg : Measurable g) (hg1 : ∀ b, ‖g b‖ ≤ 1) (v : E) :
    ∫ b, ⟪g b, v⟫ ^ 2 ∂μ ≤ ‖v‖ ^ 2 := by
  have h2 : ∀ b, ⟪g b, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := fun b => by
    rw [← sq_abs ⟪g b, v⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le (hg1 b) v) 2
  have h1 : ∫ b, ⟪g b, v⟫ ^ 2 ∂μ ≤ ∫ _, ‖v‖ ^ 2 ∂μ :=
    integral_mono (integrable_inner_sq μ hg hg1 v) (integrable_const _) h2
  simpa using h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem frameDeriv_apply (L : E → E ≃L[ℝ] E) (Q : E → E)
    (y v : E) : frameDeriv L Q y v = L (Q y) (fderiv ℝ Q y ((L y).symm v)) := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The derivative of the deformation, by the chain rule. -/
theorem fderiv_bar_mix (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Measurable Ψ)
    (hΨa : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) (s : ℝ) (S : E → E) {y : E}
    (hS : DifferentiableAt ℝ S y) :
    fderiv ℝ (fun y => 𝓑.bar (mix 𝓗 Ψ (s, y, S y))) y =
      (fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (s, y, S y)).comp
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ S y))) := by
  have h1 : HasFDerivAt (fun p => 𝓑.bar (mix 𝓗 Ψ p))
      (fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (s, y, S y)) (s, y, S y) :=
    (((𝓑.smooth Ψ hΨ hΨa).differentiable one_ne_zero) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (s, y, S y))
      ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ S y))) y :=
    (hasFDerivAt_const s y).prodMk ((hasFDerivAt_id y).prodMk hS.hasFDerivAt)
  exact (HasFDerivAt.comp y h1 h2).fderiv

/-- **The uniform bound (6.1).** The minors of order `k ≥ 3` of the deformation are bounded by those
of `S`, with a constant that does not depend on the time `s`, the point or the map `Ψ`. -/
theorem minorNorm_frameDeriv_mix_le (𝓑 : Barycentre 𝓗)
    (hDef : DeformationBound E E E) {Ψ : B → B} (hΨ : Measurable Ψ)
    (hΨa : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) (s : ℝ) (S : E → E) {y : E}
    (hS : DifferentiableAt ℝ S y) {k : ℕ} (hk : 3 ≤ k) :
    minorNorm k (frameDeriv 𝓗.L (fun y => 𝓑.bar (mix 𝓗 Ψ (s, y, S y))) y) ≤
      (2 * 𝓗.h) ^ k * 2 ^ (k - 1) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * minorNorm j (frameDeriv 𝓗.L S y) := by
  haveI := 𝓗.prob y
  haveI := 𝓗.prob (S y)
  haveI := mix_prob 𝓗 hΨ (s, y, S y)
  haveI := mix_noAtoms 𝓗 hΨa (s, y, S y)
  obtain ⟨q, hq⟩ : ∃ q, q = 𝓑.bar (mix 𝓗 Ψ (s, y, S y)) := ⟨_, rfl⟩
  have m1 : Measurable fun b => 𝓗.u b q := 𝓗.u_meas q
  have m2 : Measurable fun b => 𝓗.u (Ψ b) q := (𝓗.u_meas q).comp hΨ
  have n1 : ∀ b z, ‖𝓗.u b z‖ ≤ 1 := fun b z => (𝓗.norm_u b z).le
  obtain ⟨B₁, hB₁⟩ := exists_operator (𝓗.ν y) m1 (𝓗.u_meas y) (fun b => n1 b q) (fun b => n1 b y)
  obtain ⟨B₂, hB₂⟩ := exists_operator (𝓗.ν (S y)) m2 (𝓗.u_meas (S y)) (fun b => n1 (Ψ b) q)
    (fun b => n1 b (S y))
  have hH : ∀ w, ⟪𝓑.H (mix 𝓗 Ψ (s, y, S y)) q w, w⟫ =
      Real.cos s ^ 2 * ∫ b, ⟪𝓗.u b q, w⟫ ^ 2 ∂𝓗.ν y +
        Real.sin s ^ 2 * ∫ b, ⟪𝓗.u (Ψ b) q, w⟫ ^ 2 ∂𝓗.ν (S y) := by
    intro w
    have h1 := integral_mix 𝓗 hΨ (s, y, S y) (f := fun b => ⟪𝓗.u b q, w⟫ * ⟪𝓗.u b q, w⟫)
      ((measurable_inner_left m1 w).mul (measurable_inner_left m1 w))
      fun b => abs_inner_mul_le (n1 b q) (n1 b q) w w
    rw [𝓑.H_apply, h1]
    simp only [sq]
  have i1 : ∀ w, 0 ≤ ∫ b, ⟪𝓗.u b q, w⟫ ^ 2 ∂𝓗.ν y := fun w => integral_nonneg fun _ => sq_nonneg _
  have i2 : ∀ w, 0 ≤ ∫ b, ⟪𝓗.u (Ψ b) q, w⟫ ^ 2 ∂𝓗.ν (S y) := fun w =>
    integral_nonneg fun _ => sq_nonneg _
  refine hDef (𝓑.H (mix 𝓗 Ψ (s, y, S y)) q) (𝓑.K (mix 𝓗 Ψ (s, y, S y)) q)
    ((Real.cos s ^ 2 * 𝓗.h) • B₁) _ ((Real.sin s ^ 2 * 𝓗.h) • B₂) (frameDeriv 𝓗.L S y) 𝓗.h
    (𝓑.pair _ q) 𝓗.h_pos.le ?_ ?_ ?_ k hk
  · intro v w
    change ⟪(Real.cos s ^ 2 * 𝓗.h) • B₁ v, w⟫ ^ 2 ≤ _
    rw [real_inner_smul_left, hB₁]
    refine weighted_form_bound (sq_nonneg _) (Real.cos_sq_le_one s)
      (sq_integral_mul_le (integrable_inner_sq _ m1 (fun b => n1 b q) w)
        (integrable_inner_sq _ (𝓗.u_meas y) (fun b => n1 b y) v)
        (integrable_inner_mul _ m1 (𝓗.u_meas y) (fun b => n1 b q) (fun b => n1 b y) v w))
      (i1 w) (integral_inner_sq_le _ (𝓗.u_meas y) (fun b => n1 b y) v) (sq_nonneg _) ?_
    rw [hH w]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (i2 w))
  · intro v w
    change ⟪(Real.sin s ^ 2 * 𝓗.h) • B₂ v, w⟫ ^ 2 ≤ _
    rw [real_inner_smul_left, hB₂]
    refine weighted_form_bound (sq_nonneg _) (Real.sin_sq_le_one s)
      (sq_integral_mul_le (integrable_inner_sq _ m2 (fun b => n1 (Ψ b) q) w)
        (integrable_inner_sq _ (𝓗.u_meas (S y)) (fun b => n1 b (S y)) v)
        (integrable_inner_mul _ m2 (𝓗.u_meas (S y)) (fun b => n1 (Ψ b) q)
          (fun b => n1 b (S y)) v w))
      (i2 w) (integral_inner_sq_le _ (𝓗.u_meas (S y)) (fun b => n1 b (S y)) v) (sq_nonneg _) ?_
    rw [hH w]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (i1 w))
  · refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    have h4 := 𝓑.deriv Ψ hΨ hΨa (s, y, S y) ((𝓗.L y).symm v)
      (fderiv ℝ S y ((𝓗.L y).symm v)) w
    have h5 : frameDeriv 𝓗.L (fun y => 𝓑.bar (mix 𝓗 Ψ (s, y, S y))) y v =
        𝓗.L q (fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (s, y, S y)
          (0, (𝓗.L y).symm v, fderiv ℝ S y ((𝓗.L y).symm v))) := by
      rw [frameDeriv_apply, fderiv_bar_mix 𝓗 𝓑 hΨ hΨa s S hS, hq]
      rfl
    have h6 : ⟪((Real.cos s ^ 2 * 𝓗.h) • B₁ +
        ((Real.sin s ^ 2 * 𝓗.h) • B₂).comp (frameDeriv 𝓗.L S y)) v, w⟫ =
        Real.cos s ^ 2 * 𝓗.h * ∫ b, ⟪𝓗.u b q, w⟫ * ⟪𝓗.u b y, v⟫ ∂𝓗.ν y +
          Real.sin s ^ 2 * 𝓗.h * ∫ b, ⟪𝓗.u (Ψ b) q, w⟫ *
            ⟪𝓗.u b (S y), frameDeriv 𝓗.L S y v⟫ ∂𝓗.ν (S y) := by
      change ⟪(Real.cos s ^ 2 * 𝓗.h) • B₁ v +
        (Real.sin s ^ 2 * 𝓗.h) • B₂ (frameDeriv 𝓗.L S y v), w⟫ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hB₁, hB₂]
    simp only [← hq, ContinuousLinearEquiv.apply_symm_apply] at h4
    rw [h6, ContinuousLinearMap.comp_apply, h5, mul_assoc, mul_assoc]
    exact h4

end Mix

end HyperbolicLatticeCouplings.Lib.Taut.Deform
