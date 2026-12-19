/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Functional
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false

/-!
# The function `‖b‖ ^ s ⟪h, b⟫`

On pairs `(b, h)` of vectors of a Hilbert space the function `‖b‖ ^ s ⟪h, b⟫` is differentiable for
every `s ≥ 0`, also at `b = 0`, and its derivative is at most `(2 + s) ‖(b, h)‖ ^ (s + 1)`
(`isGrowth_weight`).
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {s : ℝ}

/-- The function `‖b‖ ^ s ⟪h, b⟫` of a pair `(b, h)`. -/
def weight (s : ℝ) (p : F × F) : ℝ := ‖p.1‖ ^ s * ⟪p.2, p.1⟫

/-- The derivative of `⟪h, b⟫`. -/
def innerDeriv (p : F × F) : F × F →L[ℝ] ℝ :=
  (innerSL ℝ p.1).comp (ContinuousLinearMap.snd ℝ F F) +
    (innerSL ℝ p.2).comp (ContinuousLinearMap.fst ℝ F F)

/-- The derivative of `weight s`. -/
def weightDeriv (s : ℝ) (p : F × F) : F × F →L[ℝ] ℝ :=
  ‖p.1‖ ^ s • innerDeriv p + (s * ‖p.1‖ ^ (s - 2) * ⟪p.2, p.1⟫) •
    (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ F F)

theorem innerDeriv_apply (p k : F × F) : innerDeriv p k = ⟪p.1, k.2⟫ + ⟪p.2, k.1⟫ := rfl

theorem weightDeriv_apply (p k : F × F) : weightDeriv s p k =
    ‖p.1‖ ^ s * (⟪p.1, k.2⟫ + ⟪p.2, k.1⟫) + s * ‖p.1‖ ^ (s - 2) * ⟪p.2, p.1⟫ * ⟪p.1, k.1⟫ := rfl

theorem hasFDerivAt_inner (p : F × F) :
    HasFDerivAt (fun q : F × F => ⟪q.2, q.1⟫) (innerDeriv p) p := by
  refine (HasFDerivAt.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
  change ⟪p.2, k.1⟫ + ⟪k.2, p.1⟫ = ⟪p.1, k.2⟫ + ⟪p.2, k.1⟫
  rw [real_inner_comm p.1 k.2, add_comm]

theorem hasFDerivAt_norm_fst_sq (p : F × F) : HasFDerivAt (fun q : F × F => ‖q.1‖ ^ 2)
    ((2 : ℝ) • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ F F)) p := by
  refine ((HasFDerivAt.inner ℝ (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_of_eventuallyEq (Eventually.of_forall fun q =>
      (real_inner_self_eq_norm_sq q.1).symm)).congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
  change ⟪p.1, k.1⟫ + ⟪k.1, p.1⟫ = 2 * ⟪p.1, k.1⟫
  rw [real_inner_comm p.1 k.1]
  ring

theorem sq_rpow {a : ℝ} (ha : 0 ≤ a) (e : ℝ) : (a ^ 2) ^ e = a ^ (2 * e) := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha]

theorem hasFDerivAt_weight (hs : 0 ≤ s) (p : F × F) :
    HasFDerivAt (weight s) (weightDeriv s p) p := by
  have hi := hasFDerivAt_inner p
  rcases eq_or_ne p.1 0 with h0 | h0
  · rcases hs.eq_or_lt with h1 | h1
    · subst h1
      have e : weight (0 : ℝ) = fun q : F × F => ⟪q.2, q.1⟫ := funext fun q => by
        rw [weight, Real.rpow_zero, one_mul]
      have e' : weightDeriv 0 p = innerDeriv p := by
        rw [weightDeriv, Real.rpow_zero, one_smul, zero_mul, zero_mul, zero_smul, add_zero]
      rw [e, e']
      exact hi
    · have e' : weightDeriv s p = 0 := by
        rw [weightDeriv, h0, norm_zero, Real.zero_rpow h1.ne', zero_smul, inner_zero_right,
          mul_zero, zero_smul, add_zero]
      have h2 : Continuous fun q : F × F => ‖q.1‖ ^ s * ‖q.2‖ :=
        (continuous_fst.norm.rpow_const fun _ => Or.inr hs).mul continuous_snd.norm
      have h3 : Tendsto (fun q : F × F => ‖q.1‖ ^ s * ‖q.2‖) (𝓝 p) (𝓝 0) := by
        have h := h2.tendsto p
        rwa [h0, norm_zero, Real.zero_rpow h1.ne', zero_mul] at h
      have h4 : weight s p = 0 := by rw [weight, h0, inner_zero_right, mul_zero]
      rw [e', hasFDerivAt_iff_isLittleO]
      refine IsLittleO.of_bound fun c hc => ?_
      filter_upwards [h3.eventually_lt_const hc] with q hq
      have h5 : ‖q.1‖ ≤ ‖q - p‖ := by
        have h := norm_fst_le (q - p)
        rwa [Prod.fst_sub, h0, sub_zero] at h
      rw [h4, sub_zero]
      change ‖weight s q - 0‖ ≤ c * ‖q - p‖
      rw [sub_zero]
      calc ‖weight s q‖ = ‖q.1‖ ^ s * |⟪q.2, q.1⟫| := by
            rw [weight, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s),
              Real.norm_eq_abs]
        _ ≤ ‖q.1‖ ^ s * (‖q.2‖ * ‖q.1‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
              (Real.rpow_nonneg (norm_nonneg _) s)
        _ = ‖q.1‖ ^ s * ‖q.2‖ * ‖q.1‖ := (mul_assoc _ _ _).symm
        _ ≤ c * ‖q - p‖ := mul_le_mul hq.le h5 (norm_nonneg _) hc.le
  · have hN : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
    have h2 := ((hasFDerivAt_norm_fst_sq p).rpow_const (p := s / 2) (Or.inl hN)).mul hi
    have e : ∀ q : F × F, (‖q.1‖ ^ 2) ^ (s / 2) = ‖q.1‖ ^ s := fun q => by
      rw [sq_rpow (norm_nonneg _)]
      congr 1
      ring
    have e' : (‖p.1‖ ^ 2) ^ (s / 2 - 1) = ‖p.1‖ ^ (s - 2) := by
      rw [sq_rpow (norm_nonneg _)]
      congr 1
      ring
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun k => ?_)
    · change ‖q.1‖ ^ s * ⟪q.2, q.1⟫ = (‖q.1‖ ^ 2) ^ (s / 2) * ⟪q.2, q.1⟫
      rw [e]
    · change (‖p.1‖ ^ 2) ^ (s / 2) * (⟪p.1, k.2⟫ + ⟪p.2, k.1⟫) +
          ⟪p.2, p.1⟫ * (s / 2 * (‖p.1‖ ^ 2) ^ (s / 2 - 1) * (2 * ⟪p.1, k.1⟫)) =
        ‖p.1‖ ^ s * (⟪p.1, k.2⟫ + ⟪p.2, k.1⟫) + s * ‖p.1‖ ^ (s - 2) * ⟪p.2, p.1⟫ * ⟪p.1, k.1⟫
      rw [e, e']
      ring

theorem rpow_sub_two_mul_le {a : ℝ} (ha : 0 ≤ a) : a ^ (s - 2) * (a * a) ≤ a ^ s := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
    exact Real.rpow_nonneg le_rfl s
  · rw [Real.rpow_sub h, Real.rpow_two, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 h.ne')]

theorem norm_weightDeriv_le (hs : 0 ≤ s) (p : F × F) :
    ‖weightDeriv s p‖ ≤ (2 + s) * ‖p‖ ^ (s + 2 - 1) := by
  have hN : 0 ≤ ‖p‖ := norm_nonneg p
  have h1 : ‖p‖ ^ (s + 2 - 1) = ‖p‖ ^ s * ‖p‖ := by
    have h : s + 1 ≠ 0 := by positivity
    rw [← Real.rpow_add_one' hN h]
    congr 1
    ring
  have hb := norm_fst_le p
  have hh := norm_snd_le p
  have h2 : ‖p.1‖ ^ s ≤ ‖p‖ ^ s := Real.rpow_le_rpow (norm_nonneg _) hb hs
  have h3 : 0 ≤ ‖p.1‖ ^ s := Real.rpow_nonneg (norm_nonneg _) s
  have h4 : 0 ≤ ‖p.1‖ ^ (s - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have h5 : 0 ≤ ‖p‖ ^ s := Real.rpow_nonneg hN s
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by linarith) (Real.rpow_nonneg hN _)) fun k => ?_
  have hK : 0 ≤ ‖k‖ := norm_nonneg k
  have k1 := norm_fst_le k
  have k2 := norm_snd_le k
  have a1 : |⟪p.1, k.2⟫| ≤ ‖p‖ * ‖k‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hb k2 (norm_nonneg _) hN)
  have a2 : |⟪p.2, k.1⟫| ≤ ‖p‖ * ‖k‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hh k1 (norm_nonneg _) hN)
  have a3 : |‖p.1‖ ^ s * (⟪p.1, k.2⟫ + ⟪p.2, k.1⟫)| ≤ ‖p‖ ^ s * (2 * (‖p‖ * ‖k‖)) := by
    rw [abs_mul, abs_of_nonneg h3]
    refine mul_le_mul h2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) h5
    linarith
  have a4 : |s * ‖p.1‖ ^ (s - 2) * ⟪p.2, p.1⟫ * ⟪p.1, k.1⟫| ≤ s * (‖p‖ ^ s * (‖p‖ * ‖k‖)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg h4]
    calc s * ‖p.1‖ ^ (s - 2) * |⟪p.2, p.1⟫| * |⟪p.1, k.1⟫|
        ≤ s * ‖p.1‖ ^ (s - 2) * (‖p.2‖ * ‖p.1‖) * (‖p.1‖ * ‖k.1‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg hs h4))
            (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = s * (‖p.1‖ ^ (s - 2) * (‖p.1‖ * ‖p.1‖) * (‖p.2‖ * ‖k.1‖)) := by ring
      _ ≤ s * (‖p‖ ^ s * (‖p‖ * ‖k‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ((rpow_sub_two_mul_le (norm_nonneg _)).trans h2)
            (mul_le_mul hh k1 (norm_nonneg _) hN) (by positivity) h5) hs
  rw [weightDeriv_apply, Real.norm_eq_abs, h1]
  refine (abs_add_le _ _).trans ((add_le_add a3 a4).trans (le_of_eq ?_))
  ring

/-- **The function `‖b‖ ^ s ⟪h, b⟫` satisfies the assumptions of
`IsGrowth.hasDerivAt_integral`.** -/
theorem isGrowth_weight (hs : 0 ≤ s) :
    IsGrowth (weight s : F × F → ℝ) (weightDeriv s) (2 + s) (s + 2) where
  nonneg := by linarith
  hasFDerivAt := hasFDerivAt_weight hs
  norm_le := norm_weightDeriv_le hs
  map_zero := by
    change ‖(0 : F)‖ ^ s * ⟪(0 : F), (0 : F)⟫ = 0
    rw [inner_zero_left, mul_zero]

end HyperbolicLatticeCouplings.Lib.Taut.Lr
