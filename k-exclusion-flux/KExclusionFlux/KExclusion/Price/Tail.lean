/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.Moments.Basic

/-!
# From exponential moments to tails and to moments

Let the exponential moments of a random variable `X` be at most those of a Poisson process with rate
one at the time `T`, moved to the mean `m`: the mean of `exp (θ * X)` is at most
`exp (θ * m + T * (exp θ - 1 - θ))` for `|θ| ≤ 1`.  Then for `s ≤ T` the probability that `X`
differs from `m` by at least `s` is at most `2 * exp (-(1 / 4 * s ^ 2 / T))`
(`measureReal_abs_ge_le`).  And for `T ≥ 1` the mean of `|X - m| ^ k` is at most
`2 * exp 1 * k ! * √T ^ k` (`integral_abs_sub_pow_le`).

The heights of K-exclusion satisfy this bound for the exponential moments (`semi_exp_height_le`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped Nat

namespace KExclusionFlux.KExclusion.Price

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {m T s : ℝ}

theorem measureReal_abs_ge_le [IsFiniteMeasure μ] (hT : 0 < T)
    (hi : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * X ω)) μ)
    (h : ∀ θ : ℝ, |θ| ≤ 1 →
      ∫ ω, Real.exp (θ * X ω) ∂μ ≤ Real.exp (θ * m + T * (Real.exp θ - 1 - θ)))
    (hs : 0 ≤ s) (hsT : s ≤ T) :
    μ.real {ω | s ≤ |X ω - m|} ≤ 2 * Real.exp (-(1 / 4 * s ^ 2 / T)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = s / (2 * T) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hθT : s = 2 * (θ * T) := by
    rw [hθ, div_mul_eq_mul_div, mul_div_mul_right _ _ hT.ne']
    ring
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  have hθa : |θ| ≤ 1 := by rwa [abs_of_nonneg hθ0]
  have hθ2 : T * θ ^ 2 = 1 / 4 * s ^ 2 / T := by
    rw [eq_div_iff hT.ne', hθT]
    ring
  have hθs : θ * s = 2 * (1 / 4 * s ^ 2 / T) := by
    rw [← hθ2, hθT]
    ring
  -- both signs of the parameter
  have h1 : ∀ η : ℝ, |η| = θ → T * (Real.exp η - 1 - η) ≤ 1 / 4 * s ^ 2 / T := by
    intro η hη
    have h2 : Real.exp η - 1 - η ≤ η ^ 2 :=
      (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hη.trans_le hθ1))
    have h3 := mul_le_mul_of_nonneg_left h2 hT.le
    rwa [← sq_abs, hη, hθ2] at h3
  have h2 : μ.real {ω | m + s ≤ X ω} ≤ Real.exp (-(1 / 4 * s ^ 2 / T)) := by
    refine (measure_ge_le_exp_mul_mgf (m + s) hθ0 (hi θ)).trans ?_
    refine (mul_le_mul_of_nonneg_left (h θ hθa) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h3 := h1 θ (abs_of_nonneg hθ0)
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : μ.real {ω | X ω ≤ m - s} ≤ Real.exp (-(1 / 4 * s ^ 2 / T)) := by
    refine (measure_le_le_exp_mul_mgf (m - s) (neg_nonpos.2 hθ0) (hi (-θ))).trans ?_
    refine (mul_le_mul_of_nonneg_left (h (-θ) (by rwa [abs_neg])) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h4 := h1 (-θ) (by rw [abs_neg, abs_of_nonneg hθ0])
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : {ω | s ≤ |X ω - m|} ⊆ {ω | m + s ≤ X ω} ∪ {ω | X ω ≤ m - s} := by
    intro ω hω
    have h5 : s ≤ |X ω - m| := hω
    rcases le_abs.1 h5 with h6 | h6
    · have h7 : m + s ≤ X ω := by linarith
      exact Or.inl h7
    · have h7 : X ω ≤ m - s := by linarith
      exact Or.inr h7
  refine (measureReal_mono h4).trans ((measureReal_union_le _ _).trans ?_)
  linarith

theorem integral_abs_sub_pow_le (hT : 1 ≤ T)
    (hi : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * X ω)) μ)
    (h : ∀ θ : ℝ, |θ| ≤ 1 →
      ∫ ω, Real.exp (θ * X ω) ∂μ ≤ Real.exp (θ * m + T * (Real.exp θ - 1 - θ))) (k : ℕ) :
    ∫ ω, |X ω - m| ^ k ∂μ ≤ 2 * Real.exp 1 * (k ! : ℝ) * Real.sqrt T ^ k := by
  have hT0 : 0 < T := one_pos.trans_le hT
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt T := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.2 hT
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hr2 : 0 < 1 / r := one_div_pos.2 hr0
  have hrT : r ^ 2 = T := by
    rw [hr]
    exact Real.sq_sqrt hT0.le
  -- the exponential moments for the two parameters `1 / r` and `-(1 / r)`
  have h1 : ∀ η : ℝ, |η| = 1 / r → Integrable (fun ω ↦ Real.exp (η * (X ω - m))) μ ∧
      ∫ ω, Real.exp (η * (X ω - m)) ∂μ ≤ Real.exp 1 := by
    intro η hη
    have e : (fun ω ↦ Real.exp (η * (X ω - m))) =
        fun ω ↦ Real.exp (-(η * m)) * Real.exp (η * X ω) := by
      funext ω
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : |η| ≤ 1 := by
      rw [hη, div_le_one hr0]
      exact hr1
    have h3 : T * (Real.exp η - 1 - η) ≤ 1 := by
      have h4 : Real.exp η - 1 - η ≤ η ^ 2 :=
        (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h2)
      have h5 : T * η ^ 2 = 1 := by
        rw [← sq_abs, hη, ← hrT, ← mul_pow, mul_one_div_cancel hr0.ne', one_pow]
      exact (mul_le_mul_of_nonneg_left h4 hT0.le).trans h5.le
    rw [e]
    refine ⟨(hi η).const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h η h2) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨hi1, h2⟩ := h1 (1 / r) (abs_of_pos hr2)
  obtain ⟨hi2, h3⟩ := h1 (-(1 / r)) ((abs_neg _).trans (abs_of_pos hr2))
  have hk : 0 < (k ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hrk : 0 < r ^ k := pow_pos hr0 k
  have h4 : ∀ ω, |X ω - m| ^ k ≤ (k ! : ℝ) * r ^ k *
      (Real.exp (1 / r * (X ω - m)) + Real.exp (-(1 / r) * (X ω - m))) := by
    intro ω
    have h5 : |1 / r * (X ω - m)| = |X ω - m| / r := by
      rw [abs_mul, abs_of_pos hr2, one_div, inv_mul_eq_div]
    have h6 := (Real.pow_div_factorial_le_exp _ (abs_nonneg (1 / r * (X ω - m))) k).trans
      (Real.exp_abs_le _)
    rw [h5, div_pow, div_div, div_le_iff₀ (mul_pos hrk hk), ← neg_mul] at h6
    refine h6.trans (le_of_eq ?_)
    ring
  have hi3 : Integrable (fun ω ↦ Real.exp (1 / r * (X ω - m)) +
      Real.exp (-(1 / r) * (X ω - m))) μ := hi1.add hi2
  have h5 : ∫ ω, |X ω - m| ^ k ∂μ ≤ ∫ ω, (k ! : ℝ) * r ^ k *
      (Real.exp (1 / r * (X ω - m)) + Real.exp (-(1 / r) * (X ω - m))) ∂μ :=
    integral_mono_of_nonneg (ae_of_all μ fun ω ↦ pow_nonneg (abs_nonneg _) k)
      (hi3.const_mul _) (ae_of_all μ h4)
  rw [integral_const_mul, integral_add hi1 hi2] at h5
  rw [← hr]
  refine h5.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h3)
    (mul_pos hk hrk).le).trans (le_of_eq ?_))
  ring

end KExclusionFlux.KExclusion.Price
