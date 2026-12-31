/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Flat.Reduction

/-!
# Towards the step as a word

* `mass_mul_vari_le_of_fiber`: the variance over the classes (base and special group) is at most
  the variance of the same function read on a larger set of words with a map onto the classes.
  Only the upper bound of the mass of a class by the mass of its words is needed.
* `exp_sum_eq_decorations`: **positive weights**.  A factor `exp (∑ R, θ R)` with `|θ R| ≤ x R` is
  a constant `exp (-∑ x)` times a sum over decorations of products of weights `q R ≥ 0`
  (section 5 of the dimension three paper).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset
open ColdIsing.Frame (avg vari)

/-- The sum of squares around any number is at least the variance times the mass. -/
theorem mass_mul_vari_le_sum {α : Type*} (S : Finset α) (μ g : α → ℝ) (μ0 : ∀ x ∈ S, 0 ≤ μ x)
    (m : ℝ) : (∑ x ∈ S, μ x) * vari S μ g ≤ ∑ x ∈ S, μ x * (g x - m) ^ 2 := by
  rcases (sum_nonneg μ0).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact sum_nonneg fun x hx ↦ mul_nonneg (μ0 x hx) (sq_nonneg _)
  rw [← ColdIsing.Flat.sum_sq_avg h g]
  obtain ⟨a, ha⟩ : ∃ a, a = avg S μ g := ⟨_, rfl⟩
  rw [← ha]
  have h0 : ∑ x ∈ S, μ x * (g x - a) = 0 := by
    have e : a * ∑ x ∈ S, μ x = ∑ x ∈ S, μ x * g x := by
      rw [ha]
      unfold avg
      exact div_mul_cancel₀ _ h.ne'
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, ← e, mul_comm, sub_self]
  have e : ∑ x ∈ S, μ x * (g x - m) ^ 2 =
      ∑ x ∈ S, μ x * (g x - a) ^ 2 + (2 * (a - m)) * ∑ x ∈ S, μ x * (g x - a) +
        (a - m) ^ 2 * ∑ x ∈ S, μ x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [e, h0, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.le)

/-- **From the classes to the words.** -/
theorem mass_mul_vari_le_of_fiber {ι ω : Type*} [DecidableEq ι] (K : Finset ι) (W : Finset ω)
    (key : ω → ι) (hkey : ∀ w ∈ W, key w ∈ K) (μ g : ι → ℝ) (ν : ω → ℝ) {b : ℝ}
    (μ0 : ∀ κ ∈ K, 0 ≤ μ κ) (ν0 : ∀ w ∈ W, 0 < ν w)
    (h : ∀ κ ∈ K, μ κ ≤ b * ∑ w ∈ W.filter (fun w ↦ key w = κ), ν w) :
    (∑ κ ∈ K, μ κ) * vari K μ g ≤
      b * ((∑ w ∈ W, ν w) * vari W ν (fun w ↦ g (key w))) := by
  have e : ∑ w ∈ W, ν w * (g (key w) - avg W ν (fun w ↦ g (key w))) ^ 2 =
      (∑ w ∈ W, ν w) * vari W ν (fun w ↦ g (key w)) := by
    rcases W.eq_empty_or_nonempty with h0 | h0
    · rw [h0, sum_empty, sum_empty, zero_mul]
    · exact ColdIsing.Flat.sum_sq_avg (sum_pos ν0 h0) _
  rw [← e]
  obtain ⟨m, hm⟩ : ∃ m, m = avg W ν (fun w ↦ g (key w)) := ⟨_, rfl⟩
  rw [← hm]
  refine (mass_mul_vari_le_sum K μ g μ0 m).trans ?_
  rw [← sum_fiberwise_of_maps_to hkey fun w ↦ ν w * (g (key w) - m) ^ 2, mul_sum]
  refine sum_le_sum fun κ hκ ↦ ?_
  have e₁ : ∑ w ∈ W.filter (fun w ↦ key w = κ), ν w * (g (key w) - m) ^ 2 =
      (∑ w ∈ W.filter (fun w ↦ key w = κ), ν w) * (g κ - m) ^ 2 := by
    rw [sum_mul]
    exact sum_congr rfl fun w hw ↦ by rw [(mem_filter.1 hw).2]
  rw [e₁, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h κ hκ) (sq_nonneg _)

/-- The weight of a decoration is nonnegative and small. -/
theorem decoration_weight {θ x : ℝ} (h : |θ| ≤ x) :
    0 ≤ Real.exp (θ + x) - 1 ∧ Real.exp (θ + x) - 1 ≤ 2 * x * Real.exp (2 * x) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  refine ⟨sub_nonneg.2 (Real.one_le_exp (by linarith)), ?_⟩
  have h₃ : Real.exp (θ + x) ≤ Real.exp (2 * x) := Real.exp_le_exp.2 (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * x))) (Real.exp_pos (2 * x)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₄
  linarith

/-- **Positive weights.** -/
theorem exp_sum_eq_decorations {α : Type*} [DecidableEq α] (S : Finset α) (θ x : α → ℝ) :
    Real.exp (∑ R ∈ S, θ R) =
      Real.exp (-∑ R ∈ S, x R) * ∑ D ∈ S.powerset, ∏ R ∈ D, (Real.exp (θ R + x R) - 1) := by
  rw [← prod_one_add]
  have e : ∏ R ∈ S, (1 + (Real.exp (θ R + x R) - 1)) = Real.exp (∑ R ∈ S, (θ R + x R)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun R _ ↦ by ring
  rw [e, ← Real.exp_add, sum_add_distrib]
  exact congrArg _ (by ring)

end ColdIsing.Stepped
