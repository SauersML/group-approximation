/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Two means compared through a coupling

The step from defects to words, part (c) of Lemma 5 of the paper on surfaces: the means of a
function on two finite sets are compared through weighted pairs whose marginals have bounded
densities.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Words

variable {Ω : Type*}

/-- If the pairs have weights of total mass one, whose marginals have densities at most `A` and
`B`, then the squared difference of the two means is bounded by the two variances and the mean
squared change. -/
theorem sq_mean_sub_le (X Y : Finset Ω) (g : Ω → ℝ) (k : Ω → Ω → ℝ) {A B : ℝ}
    (hk : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ k x y) (h1 : ∑ x ∈ X, ∑ y ∈ Y, k x y = 1)
    (hX : ∀ x ∈ X, ∑ y ∈ Y, k x y ≤ A / X.card) (hY : ∀ y ∈ Y, ∑ x ∈ X, k x y ≤ B / Y.card) :
    ((∑ x ∈ X, g x) / X.card - (∑ y ∈ Y, g y) / Y.card) ^ 2 ≤
      3 * (A * ((∑ x ∈ X, (g x - (∑ z ∈ X, g z) / X.card) ^ 2) / X.card) +
        ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 +
        B * ((∑ y ∈ Y, (g y - (∑ z ∈ Y, g z) / Y.card) ^ 2) / Y.card)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ z ∈ X, g z) / X.card := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = (∑ z ∈ Y, g z) / Y.card := ⟨_, rfl⟩
  rw [← hm, ← hm']
  have hpt : ∀ x y, (m - m') ^ 2 ≤ 3 * ((g x - m) ^ 2 + (g x - g y) ^ 2 + (g y - m') ^ 2) := by
    intro x y
    nlinarith [sq_nonneg (g x - m + (g x - g y)), sq_nonneg (g x - m - (g y - m')),
      sq_nonneg (g x - g y + (g y - m'))]
  have h : (m - m') ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ Y, k x y * (3 * ((g x - m) ^ 2 + (g x - g y) ^ 2 + (g y - m') ^ 2)) := by
    calc (m - m') ^ 2 = ∑ x ∈ X, ∑ y ∈ Y, k x y * (m - m') ^ 2 := by
          simp_rw [← sum_mul]
          rw [h1, one_mul]
      _ ≤ _ := sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦
          mul_le_mul_of_nonneg_left (hpt x y) (hk x hx y hy)
  have hx : ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - m) ^ 2 ≤
      A * ((∑ x ∈ X, (g x - m) ^ 2) / X.card) := by
    rw [sum_div, mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hX x hx) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have hy : ∑ x ∈ X, ∑ y ∈ Y, k x y * (g y - m') ^ 2 ≤
      B * ((∑ y ∈ Y, (g y - m') ^ 2) / Y.card) := by
    rw [sum_comm, sum_div, mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hY y hy) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have e : ∑ x ∈ X, ∑ y ∈ Y, k x y * (3 * ((g x - m) ^ 2 + (g x - g y) ^ 2 + (g y - m') ^ 2)) =
      3 * (∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - m) ^ 2 +
        ∑ x ∈ X, ∑ y ∈ Y, k x y * (g x - g y) ^ 2 +
        ∑ x ∈ X, ∑ y ∈ Y, k x y * (g y - m') ^ 2) := by
    simp only [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  rw [e] at h
  linarith

end ColdIsing.Words
