/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Quotient.Statement
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# One map with the area formula

If Stokes' theorem makes the integrals of `J · φ(Q)` vanish on all test functions `φ`, then the number
of preimages, counted with signs, is constant almost everywhere.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

variable {H₁ H₂ : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂]
  {μ₁ : Measure H₁} {μ₂ : Measure H₂} {Q : H₁ → H₂} {J : H₁ → ℝ} {D : H₂ → ℤ}

/-- A bounded function that vanishes outside one of the sets `K j` can be integrated against the
pulled back Jacobian. -/
theorem integrable_jac_mul (hQ : Measurable Q) (hJ : Measurable J) {A : Set H₂}
    (hA : MeasurableSet A) (hJA : IntegrableOn J (Q ⁻¹' A) μ₁) {φ : H₂ → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ z, |φ z| ≤ C) (hφA : ∀ z, z ∉ A → φ z = 0) :
    Integrable (fun y => J y * φ (Q y)) μ₁ := by
  have h1 : Integrable ((Q ⁻¹' A).indicator J) μ₁ := (integrable_indicator_iff (hQ hA)).2 hJA
  refine (h1.norm.const_mul C).mono' (hJ.mul (hφ.comp hQ)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  by_cases hy : Q y ∈ A
  · rw [indicator_of_mem (show y ∈ Q ⁻¹' A from hy), norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rw [indicator_of_notMem (show y ∉ Q ⁻¹' A from hy), hφA _ hy, mul_zero, norm_zero, mul_zero]

/-- **The signed number of preimages is constant**, if the integrals of `J · φ(Q)` vanish for all
test functions `φ`. -/
theorem AreaFormula.exists_const (h : AreaFormula μ₁ μ₂ Q J D) (hQ : Measurable Q)
    (hJ : Measurable J) (T : TestSystem μ₂) (hJK : ∀ j, IntegrableOn J (Q ⁻¹' T.K j) μ₁)
    (h0 : ∀ φ ∈ T.tests, ∫ y, J y * φ (Q y) ∂μ₁ = 0) :
    ∃ c : ℝ, ∀ᵐ z ∂μ₂, (D z : ℝ) = c := by
  refine T.const _ (fun j => ?_) fun φ hφ => ?_
  · have h1 : Measurable ((T.K j).indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator (T.measurableSet_K j)
    have h2 : Integrable (fun y => J y * (T.K j).indicator (fun _ => (1 : ℝ)) (Q y)) μ₁ := by
      refine integrable_jac_mul hQ hJ (T.measurableSet_K j) (hJK j) h1 (C := 1) (fun z => ?_)
        fun z hz => indicator_of_notMem hz _
      by_cases hz : z ∈ T.K j
      · rw [indicator_of_mem hz, abs_one]
      · rw [indicator_of_notMem hz, abs_zero]
        exact zero_le_one
    have h3 := (h.signed _ h1 h2).1
    rw [← integrable_indicator_iff (T.measurableSet_K j)]
    refine h3.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ T.K j
    · simp only [indicator_of_mem hz, mul_one]
    · simp only [indicator_of_notMem hz, mul_zero]
  · obtain ⟨C, hC⟩ := T.bounded_of_mem φ hφ
    obtain ⟨j, hj⟩ := T.support_of_mem φ hφ
    have hm := T.measurable_of_mem φ hφ
    rw [← (h.signed _ hm
      (integrable_jac_mul hQ hJ (T.measurableSet_K j) (hJK j) hm hC hj)).2]
    exact h0 φ hφ

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
