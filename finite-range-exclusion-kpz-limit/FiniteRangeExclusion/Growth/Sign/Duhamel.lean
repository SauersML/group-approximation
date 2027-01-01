/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Duhamel's formula for the exponential in a Banach algebra

`exp (t P) - exp (t Q) = ∫ exp ((t - s) P) (P - Q) exp (s Q) ds` over `0 ≤ s ≤ t`, for any two elements
of a real Banach algebra (`exp_sub_exp`), and so `P ↦ exp (t P)` has at `P` the derivative
`H ↦ ∫ exp ((t - s) P) H exp (s P) ds` (`hasFDerivAt_exp_smul`).
-/

@[expose] public section

set_option autoImplicit false

open NormedSpace Filter Topology

namespace FiniteRangeExclusion.Growth.Sign

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem continuous_exp : Continuous (exp : 𝔸 → 𝔸) :=
  continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

theorem continuous_exp_smul (P : 𝔸) : Continuous fun s : ℝ => exp (s • P) :=
  continuous_exp.comp (continuous_id.smul continuous_const)

/-- **Duhamel's formula** for the difference of two exponentials. -/
theorem exp_sub_exp (P Q : 𝔸) (t : ℝ) :
    exp (t • P) - exp (t • Q) =
      ∫ s in (0 : ℝ)..t, exp ((t - s) • P) * (P - Q) * exp (s • Q) := by
  have alg : ∀ X Y : 𝔸, X * (P - Q) * Y = -(-(X * P) * Y + X * (Q * Y)) := fun X Y => by
    rw [mul_sub, sub_mul, neg_mul, neg_add, neg_neg, mul_assoc X Q Y, sub_eq_add_neg]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(exp ((t - s) • P) * exp (s • Q)))
      (exp ((t - s) • P) * (P - Q) * exp (s • Q)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => exp ((t - s) • P)) (-(exp ((t - s) • P) * P)) s :=
      HasDerivAt.comp_const_sub t s (hasDerivAt_exp_smul_const P (t - s))
    have h2 : HasDerivAt (fun s : ℝ => exp (s • Q)) (Q * exp (s • Q)) s :=
      hasDerivAt_exp_smul_const' Q s
    rw [alg]
    exact (HasDerivAt.mul h1 h2).neg
  have hc : Continuous fun s : ℝ => exp ((t - s) • P) * (P - Q) * exp (s • Q) :=
    (((continuous_exp_smul P).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_smul Q)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable 0 t)]
  simp only [sub_self, zero_smul, exp_zero, one_mul, mul_one, sub_zero]
  abel

/-- The same with the two exponentials in the other order. -/
theorem exp_sub_exp' (P Q : 𝔸) (t : ℝ) :
    exp (t • P) - exp (t • Q) =
      ∫ s in (0 : ℝ)..t, exp ((t - s) • Q) * (P - Q) * exp (s • P) := by
  have e : ∀ s : ℝ, exp ((t - s) • Q) * (P - Q) * exp (s • P) =
      -(exp ((t - s) • Q) * (Q - P) * exp (s • P)) := by
    intro s
    rw [← neg_sub Q P, mul_neg, neg_mul]
  simp only [e]
  rw [intervalIntegral.integral_neg, ← exp_sub_exp Q P t, neg_sub]

/-- The integrand of the derivative, as a linear map in the direction `H`. -/
noncomputable def sandwich (t : ℝ) (P Q : 𝔸) (s : ℝ) : 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mulLeftRight ℝ 𝔸 (exp ((t - s) • P)) (exp (s • Q))

omit [CompleteSpace 𝔸] in
theorem sandwich_apply (t : ℝ) (P Q H : 𝔸) (s : ℝ) :
    sandwich t P Q s H = exp ((t - s) • P) * H * exp (s • Q) :=
  ContinuousLinearMap.mulLeftRight_apply _ _ _ _ _

theorem continuous_sandwich (t : ℝ) (Q : 𝔸) :
    Continuous (Function.uncurry fun (P : 𝔸) (s : ℝ) => sandwich t P Q s) := by
  have h1 : Continuous fun p : 𝔸 × ℝ => exp ((t - p.2) • p.1) :=
    continuous_exp.comp ((continuous_const.sub continuous_snd).smul continuous_fst)
  have h2 : Continuous fun p : 𝔸 × ℝ => exp (p.2 • Q) :=
    (continuous_exp_smul Q).comp continuous_snd
  exact ((ContinuousLinearMap.mulLeftRight ℝ 𝔸).continuous.comp h1).clm_apply h2

theorem continuous_sandwich_right (t : ℝ) (P Q : 𝔸) : Continuous (sandwich t P Q) := by
  have h1 : Continuous fun s : ℝ => exp ((t - s) • P) :=
    (continuous_exp_smul P).comp (continuous_const.sub continuous_id)
  exact ((ContinuousLinearMap.mulLeftRight ℝ 𝔸).continuous.comp h1).clm_apply (continuous_exp_smul Q)

/-- The derivative of `P ↦ exp (t P)`. -/
noncomputable def duhamelMap (t : ℝ) (P : 𝔸) : 𝔸 →L[ℝ] 𝔸 :=
  ∫ s in (0 : ℝ)..t, sandwich t P P s

theorem duhamelMap_apply (t : ℝ) (P H : 𝔸) :
    duhamelMap t P H = ∫ s in (0 : ℝ)..t, exp ((t - s) • P) * H * exp (s • P) := by
  rw [duhamelMap, ContinuousLinearMap.intervalIntegral_apply
    ((continuous_sandwich_right t P P).intervalIntegrable 0 t)]
  exact intervalIntegral.integral_congr fun s _ => sandwich_apply t P P H s

/-- **The derivative of the exponential** in a noncommutative Banach algebra. -/
theorem hasFDerivAt_exp_smul (t : ℝ) (P : 𝔸) :
    HasFDerivAt (fun P : 𝔸 => exp (t • P)) (duhamelMap t P) P := by
  let Φ : 𝔸 → 𝔸 →L[ℝ] 𝔸 := fun Q => ∫ s in (0 : ℝ)..t, sandwich t Q P s
  have hΦ : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_sandwich t P) 0 t
  have hdiff : ∀ Q, exp (t • Q) - exp (t • P) = Φ Q (Q - P) := by
    intro Q
    have e : Φ Q (Q - P) = ∫ s in (0 : ℝ)..t, sandwich t Q P s (Q - P) :=
      ContinuousLinearMap.intervalIntegral_apply
        ((continuous_sandwich_right t Q P).intervalIntegrable 0 t) (Q - P)
    rw [e, exp_sub_exp]
    exact intervalIntegral.integral_congr fun s _ => (sandwich_apply t Q P (Q - P) s).symm
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hnear : ∀ᶠ Q in 𝓝 P, ‖Φ Q - Φ P‖ < c := by
    have h1 : Tendsto (fun Q => ‖Φ Q - Φ P‖) (𝓝 P) (𝓝 ‖Φ P - Φ P‖) :=
      ((hΦ.sub continuous_const).norm).tendsto P
    rw [sub_self, norm_zero] at h1
    exact (tendsto_order.1 h1).2 c hc
  filter_upwards [hnear] with Q hQ
  have e : exp (t • Q) - exp (t • P) - duhamelMap t P (Q - P) = (Φ Q - Φ P) (Q - P) := by
    rw [hdiff Q]
    rfl
  rw [e]
  exact ((Φ Q - Φ P).le_opNorm (Q - P)).trans (mul_le_mul_of_nonneg_right hQ.le (norm_nonneg _))

end FiniteRangeExclusion.Growth.Sign
