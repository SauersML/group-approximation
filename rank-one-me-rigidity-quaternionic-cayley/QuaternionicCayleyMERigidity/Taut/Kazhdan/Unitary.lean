/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages of a unitary representation over functions with compact support

Let `ρ` be a strongly continuous representation of a group on a real Hilbert space by isometries.
For a continuous function `f` with compact support, `avg f v` is the integral of `f g • ρ g v`. On a
unimodular group the average over a symmetric function is self-adjoint (`avg_adjoint`).

If the inner products of a vector with the range of a self-adjoint operator are small, the vector is
close to the kernel (`exists_near_ker`).
-/

@[expose] public section

open MeasureTheory Topology

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

/-! ### Averages over a group -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ρ : G →* (H ≃ₗᵢ[ℝ] H))

/-- The integral of `f g • ρ g v`. -/
def avg (f : G → ℝ) (v : H) : H := ∫ g, f g • ρ g v ∂μ

variable {μ ρ} {f : G → ℝ}

theorem integrable_avg (hρ : ∀ v, Continuous fun g => ρ g v)
    (hf : Continuous f) (hc : HasCompactSupport f) (v : H) :
    Integrable (fun g => f g • ρ g v) μ :=
  (hf.smul (hρ v)).integrable_of_hasCompactSupport
    (hc.smul_right : HasCompactSupport (f • fun g => ρ g v))

theorem map_avg (h : G) (f : G → ℝ) (v : H) :
    ρ h (avg μ ρ f v) = avg μ ρ (fun g => f (h⁻¹ * g)) v := by
  have h1 := (ρ h).toContinuousLinearEquiv.integral_comp_comm (μ := μ) fun g => f g • ρ g v
  have h2 := integral_mul_left_eq_self (μ := μ) (fun g => f (h⁻¹ * g) • ρ g v) h
  refine h1.symm.trans (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) h2)
  change ρ h (f g • ρ g v) = f (h⁻¹ * (h * g)) • ρ (h * g) v
  rw [map_smul, inv_mul_cancel_left, map_mul]
  rfl

theorem inner_avg (hρ : ∀ v, Continuous fun g => ρ g v) (hf : Continuous f)
    (hc : HasCompactSupport f) (v w : H) :
    inner ℝ w (avg μ ρ f v) = ∫ g, f g * inner ℝ w (ρ g v) ∂μ := by
  rw [avg, ← integral_inner (integrable_avg hρ hf hc v) w]
  simp only [inner_smul_right]

theorem inner_apply_left (g : G) (v w : H) : inner ℝ (ρ g v) w = inner ℝ v (ρ g⁻¹ w) := by
  rw [← (ρ g).inner_map_map v (ρ g⁻¹ w)]
  congr 1
  change w = (ρ g * ρ g⁻¹) w
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- On a unimodular group the inversion preserves integrals. The constant is found from one
symmetric function. -/
theorem integral_inv_eq [μ.IsMulRightInvariant] {f₀ : G → ℝ} (h₀ : Continuous f₀)
    (hc₀ : HasCompactSupport f₀) (hs : ∀ g, f₀ g⁻¹ = f₀ g) (h1 : ∫ g, f₀ g ∂μ = 1)
    (hf : Continuous f) (hc : HasCompactSupport f) : ∫ g, f g⁻¹ ∂μ = ∫ g, f g ∂μ := by
  obtain ⟨c, hcμ⟩ :=
    Measure.exists_integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ.inv μ
  have he : ∀ k : G → ℝ, ∫ g, k g ∂μ.inv = ∫ g, k g⁻¹ ∂μ := fun k =>
    (MeasurableEquiv.inv G).measurableEmbedding.integral_map k
  have h2 := hcμ f₀ h₀ hc₀
  have h3 := hcμ f hf hc
  rw [he, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h2 h3
  simp only [hs] at h2
  rw [h1, mul_one] at h2
  rw [h3, ← h2, one_mul]

/-- The average over a symmetric function is self-adjoint. -/
theorem avg_adjoint [μ.IsMulRightInvariant] {f₀ : G → ℝ} (h₀ : Continuous f₀)
    (hc₀ : HasCompactSupport f₀) (hs₀ : ∀ g, f₀ g⁻¹ = f₀ g) (h1 : ∫ g, f₀ g ∂μ = 1)
    (hρ : ∀ v, Continuous fun g => ρ g v) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ g, f g⁻¹ = f g) (v w : H) :
    inner ℝ (avg μ ρ f v) w = inner ℝ v (avg μ ρ f w) := by
  have h2 : Continuous fun g => f g * inner ℝ v (ρ g w) :=
    hf.mul (continuous_const.inner (hρ w))
  have h3 := integral_inv_eq h₀ hc₀ hs₀ h1 h2 (hc.mul_right (f' := fun g => inner ℝ v (ρ g w)))
  rw [real_inner_comm w (avg μ ρ f v), inner_avg hρ hf hc, inner_avg hρ hf hc]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) h3
  change f g * inner ℝ w (ρ g v) = f g⁻¹ * inner ℝ v (ρ g⁻¹ w)
  rw [hs, real_inner_comm, inner_apply_left]

theorem norm_avg_sub_le (hρ : ∀ v, Continuous fun g => ρ g v) (hf : Continuous f)
    (hc : HasCompactSupport f) (v : H) {ε : ℝ} (hε : ∀ g, f g ≠ 0 → ‖ρ g v - v‖ ≤ ε) :
    ‖avg μ ρ f v - (∫ g, f g ∂μ) • v‖ ≤ (∫ g, |f g| ∂μ) * ε := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) hc
  have h1 : avg μ ρ f v - (∫ g, f g ∂μ) • v = ∫ g, f g • (ρ g v - v) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (integrable_avg hρ hf hc v) (hi.smul_const v), integral_smul_const, avg]
  rw [h1, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const ε) (Filter.Eventually.of_forall fun g => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne (f g) 0 with h0 | h0
  · rw [h0, abs_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hε g h0) (abs_nonneg _)

theorem norm_avg_le (hf : Continuous f) (hc : HasCompactSupport f) (v : H) :
    ‖avg μ ρ f v‖ ≤ (∫ g, |f g| ∂μ) * ‖v‖ := by
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) hc
  rw [avg, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const ‖v‖)
    (Filter.Eventually.of_forall fun g => ?_)
  rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]

variable (μ ρ) in
/-- The average over a function, as an operator. -/
def avgL (hρ : ∀ v, Continuous fun g => ρ g v) (hf : Continuous f) (hc : HasCompactSupport f) :
    H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := avg μ ρ f
      map_add' := fun v w => by
        rw [avg, avg, avg, ← integral_add (integrable_avg hρ hf hc v) (integrable_avg hρ hf hc w)]
        simp only [map_add, smul_add]
      map_smul' := fun a v => by
        rw [avg, avg, RingHom.id_apply, ← integral_smul]
        simp only [map_smul, smul_comm a] }
    (∫ g, |f g| ∂μ) (norm_avg_le hf hc)

theorem avgL_apply (hρ : ∀ v, Continuous fun g => ρ g v) (hf : Continuous f)
    (hc : HasCompactSupport f) (v : H) : avgL μ ρ hρ hf hc v = avg μ ρ f v := rfl

end General

/-! ### The kernel of a self-adjoint operator -/

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If the inner products of `f` with the range of a self-adjoint operator `S` are small compared to
the norm, `f` is close to the kernel of `S`. -/
theorem exists_near_ker (S : H →L[ℝ] H) (hS : ∀ v w, inner ℝ (S v) w = inner ℝ v (S w)) (f : H)
    {κ : ℝ} (hκ : 0 ≤ κ) (hf : ∀ w, |inner ℝ f (S w)| ≤ κ * ‖S w‖) :
    ∃ f₂, S f₂ = 0 ∧ ‖f - f₂‖ ≤ κ := by
  let W : Submodule ℝ H := (LinearMap.range (S : H →ₗ[ℝ] H)).topologicalClosure
  have hWc : IsClosed (W : Set H) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace W := hWc.completeSpace_coe
  obtain ⟨f₁, hf₁, f₂, hf₂, hff⟩ := W.exists_add_mem_mem_orthogonal f
  have hW : ∀ w, S w ∈ W := fun w => Submodule.le_topologicalClosure _ ⟨w, rfl⟩
  have h1 : ∀ x ∈ W, inner ℝ f x ≤ κ * ‖x‖ := by
    have hcl : IsClosed {x : H | inner ℝ f x ≤ κ * ‖x‖} :=
      isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
    intro x hx
    refine closure_minimal (s := (LinearMap.range (S : H →ₗ[ℝ] H) : Set H)) ?_ hcl hx
    rintro _ ⟨w, rfl⟩
    exact (le_abs_self _).trans (hf w)
  refine ⟨f₂, ?_, ?_⟩
  · refine ext_inner_right ℝ fun w => ?_
    rw [hS, inner_zero_left, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hf₂ (S w) (hW w)
  · have h2 : f - f₂ = f₁ := by
      rw [hff, add_sub_cancel_right]
    have h3 : inner ℝ f f₁ = ‖f₁‖ ^ 2 := by
      rw [hff, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm,
        (Submodule.mem_orthogonal _ _).1 hf₂ f₁ hf₁, add_zero]
    have h4 := h1 f₁ hf₁
    rw [h3] at h4
    rw [h2]
    rcases eq_or_lt_of_le (norm_nonneg f₁) with h5 | h5
    · rwa [← h5]
    · exact le_of_mul_le_mul_right (by rwa [← sq]) h5

end Projection

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
