/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Bounded continuous functions and smooth functions with bounded support

* `second_difference`: if the second derivative of `g` is at most `M`, then
  `g s - g (s + ε) - g (s + 2 * ε) + g (s + 3 * ε)` is at most `2 * M * ε ^ 2`.
* `exists_smooth`: a bounded continuous `φ` differs by at most `η + η * y ^ 2` from a smooth
  function that is zero outside a bounded set.
-/

@[expose] public section

set_option autoImplicit false

open Metric Set
open scoped BoundedContinuousFunction ContDiff

namespace FiniteRangeExclusion.Growth.Exact

theorem second_difference {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ}
    (hM : ∀ y, ‖deriv (deriv g) y‖ ≤ M) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |g s - g (s + ε) - g (s + 2 * ε) + g (s + 3 * ε)| ≤ 2 * M * ε ^ 2 := by
  obtain ⟨d1, h1⟩ := contDiff_infty_iff_deriv.1 hg
  obtain ⟨d2, _⟩ := contDiff_infty_iff_deriv.1 h1
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ t, w t = g (t + ε) - g t := ⟨_, fun _ ↦ rfl⟩
  have dw : ∀ t, HasDerivAt w (deriv g (t + ε) - deriv g t) t := fun t ↦ by
    have e : w = fun t ↦ g (t + ε) - g t := funext hw
    rw [e]
    exact ((d1 (t + ε)).hasDerivAt.comp_add_const t ε).sub (d1 t).hasDerivAt
  have b1 : ∀ t, ‖deriv w t‖ ≤ M * ε := fun t ↦ by
    have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := univ)
      (fun x _ ↦ d2 x) (fun x _ ↦ hM x) convex_univ (mem_univ t) (mem_univ (t + ε))
    rw [(dw t).deriv]
    rwa [add_sub_cancel_left, Real.norm_of_nonneg hε] at h2
  have h3 := Convex.norm_image_sub_le_of_norm_deriv_le (f := w) (s := univ)
    (fun x _ ↦ (dw x).differentiableAt) (fun x _ ↦ b1 x) convex_univ (mem_univ s)
    (mem_univ (s + 2 * ε))
  rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε), hw, hw,
    Real.norm_eq_abs] at h3
  have e1 : s + 3 * ε = s + 2 * ε + ε := by ring
  have e2 : g s - g (s + ε) - g (s + 2 * ε) + g (s + 2 * ε + ε) =
      g (s + 2 * ε + ε) - g (s + 2 * ε) - (g (s + ε) - g s) := by ring
  have e3 : M * ε * (2 * ε) = 2 * M * ε ^ 2 := by ring
  rw [e1, e2, ← e3]
  exact h3

/-- Smooth functions with bounded support are close to a bounded continuous function, except far
out. -/
theorem exists_smooth (φ : ℝ →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (g : ℝ → ℝ) (r M : ℝ), 0 < M ∧ (∀ y, r ≤ |y| → g y = 0) ∧
      (∀ s ε : ℝ, 0 ≤ ε → |g s - g (s + ε) - g (s + 2 * ε) + g (s + 3 * ε)| ≤ 2 * M * ε ^ 2) ∧
        ∀ y, |φ y - g y| ≤ η + η * y ^ 2 := by
  -- cut `φ` off outside `[-L, L]`
  obtain ⟨L, hL⟩ : ∃ L, L = ‖φ‖ / η + 1 := ⟨_, rfl⟩
  have h0 : 0 ≤ ‖φ‖ / η := by positivity
  have L1 : 1 ≤ L := by linarith
  have L2 : ‖φ‖ ≤ η * L ^ 2 := by
    have h1 : ‖φ‖ / η ≤ L ^ 2 := by nlinarith
    rw [div_le_iff₀ hη] at h1
    linarith
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun y ↦ max 0 (min 1 (L + 1 - |y|)) := ⟨_, rfl⟩
  have cχ : Continuous χ := by
    rw [hχ]
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have χ1 : ∀ y, |y| ≤ L → χ y = 1 := fun y hy ↦ by
    rw [hχ]
    change max 0 (min 1 (L + 1 - |y|)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have χ0 : ∀ y, L + 1 ≤ |y| → χ y = 0 := fun y hy ↦ by
    rw [hχ]
    change max 0 (min 1 (L + 1 - |y|)) = 0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have χm : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y ↦ by
    rw [hχ]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun y ↦ χ y * φ y := ⟨_, rfl⟩
  have cψ : Continuous ψ := by
    rw [hψ]
    exact cχ.mul φ.continuous
  have ψ0 : ∀ y, L + 1 ≤ |y| → ψ y = 0 := fun y hy ↦ by
    rw [hψ]
    change χ y * φ y = 0
    rw [χ0 y hy, zero_mul]
  have far : ∀ y, |φ y - ψ y| ≤ η * y ^ 2 := fun y ↦ by
    rw [hψ]
    change |φ y - χ y * φ y| ≤ η * y ^ 2
    by_cases hy : |y| ≤ L
    · rw [χ1 y hy, one_mul, sub_self, abs_zero]
      positivity
    · have h1 : L ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (by linarith) (not_le.1 hy).le 2
      have h2 : |φ y - χ y * φ y| = (1 - χ y) * |φ y| := by
        rw [← abs_of_nonneg (sub_nonneg.2 (χm y).2), ← abs_mul]
        exact congrArg abs (by ring)
      have h3 : |φ y| ≤ ‖φ‖ := φ.norm_coe_le_norm y
      have h4 := mul_le_mul_of_nonneg_left h1 hη.le
      have h5 := mul_nonneg (χm y).1 (abs_nonneg (φ y))
      rw [h2]
      linarith
  -- a smooth function close to it
  have uc : UniformContinuousOn ψ (Icc (-(L + 3)) (L + 3)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous cψ.continuousOn
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuousOn_iff.1 uc η hη
  obtain ⟨g, sg, hg⟩ := cψ.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  have in_ball : ∀ {a x : ℝ}, x ∈ ball a (min 1 δ) → |x - a| < 1 ∧ dist x a < δ := by
    intro a x hx
    rw [mem_ball, lt_min_iff] at hx
    exact ⟨by rw [← Real.dist_eq]; exact hx.1, hx.2⟩
  have g0 : ∀ y, L + 2 ≤ |y| → g y = 0 := fun y hy ↦ by
    have h1 := hg y 0 fun x hx ↦ by
      have h2 := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm] at h2
      rw [ψ0 x (by linarith [(in_ball hx).1]), ψ0 y (by linarith), dist_self]
    rw [dist_le_zero] at h1
    rw [h1, ψ0 y (by linarith)]
  have close : ∀ y, |ψ y - g y| ≤ η := fun y ↦ by
    by_cases hy : L + 2 ≤ |y|
    · rw [g0 y hy, ψ0 y (by linarith), sub_self, abs_zero]
      exact hη.le
    · obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hy)
      rw [abs_sub_comm, ← Real.dist_eq]
      refine hg y η fun x hx ↦ ?_
      obtain ⟨h3, h4⟩ := abs_lt.1 (in_ball hx).1
      exact (near x ⟨by linarith, by linarith⟩ y ⟨by linarith, by linarith⟩ (in_ball hx).2).le
  -- its second derivative is bounded
  obtain ⟨_, s1⟩ := contDiff_infty_iff_deriv.1 sg
  obtain ⟨_, s2⟩ := contDiff_infty_iff_deriv.1 s1
  have sup : HasCompactSupport g := HasCompactSupport.intro (isCompact_Icc (a := -(L + 2))
    (b := L + 2)) fun y hy ↦ g0 y (not_lt.1 fun h1 ↦ hy ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩)
  obtain ⟨M, hM⟩ := s2.continuous.bounded_above_of_compact_support sup.deriv.deriv
  refine ⟨g, L + 2, |M| + 1, by positivity, g0, fun s ε hε ↦ second_difference sg (fun y ↦
    (hM y).trans ((le_abs_self M).trans (by linarith))) s hε, fun y ↦ ?_⟩
  have h1 := abs_add_le (φ y - ψ y) (ψ y - g y)
  rw [sub_add_sub_cancel] at h1
  linarith [far y, close y]

end FiniteRangeExclusion.Growth.Exact
