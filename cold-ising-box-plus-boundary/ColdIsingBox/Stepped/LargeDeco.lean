/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Large sets of decorations have small weight (P7 L13)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset

variable {α : Type*} {S : Finset α} {q w : α → ℝ} {t m : ℝ}

/-- **Exponential Chebyshev for a product measure.** The sets of total size at least `m` carry
at most the fraction `exp (Σ q (exp (t w) − 1) − t m)` of the weight. -/
theorem sum_large_le (hq : ∀ x ∈ S, 0 ≤ q x) (hw : ∀ x ∈ S, 0 ≤ w x) (ht : 0 ≤ t) (m : ℝ) :
    ∑ D ∈ S.powerset.filter (fun D ↦ m ≤ ∑ x ∈ D, w x), ∏ x ∈ D, q x ≤
      Real.exp (∑ x ∈ S, q x * (Real.exp (t * w x) - 1) - t * m) * ∏ x ∈ S, (1 + q x) := by
  have one : ∀ x ∈ S, 1 ≤ Real.exp (t * w x) := fun x hx ↦
    Real.one_le_exp (mul_nonneg ht (hw x hx))
  have step : ∀ D ∈ S.powerset.filter (fun D ↦ m ≤ ∑ x ∈ D, w x),
      ∏ x ∈ D, q x ≤ Real.exp (-(t * m)) * ∏ x ∈ D, (q x * Real.exp (t * w x)) := by
    intro D hD
    obtain ⟨sub, big⟩ := mem_filter.1 hD
    rw [mem_powerset] at sub
    have nn : 0 ≤ ∏ x ∈ D, q x := prod_nonneg fun x hx ↦ hq x (sub hx)
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
    have : 1 ≤ Real.exp (-(t * m)) * Real.exp (t * ∑ x ∈ D, w x) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left big ht
      linarith
    calc ∏ x ∈ D, q x = (∏ x ∈ D, q x) * 1 := (mul_one _).symm
      _ ≤ (∏ x ∈ D, q x) * (Real.exp (-(t * m)) * Real.exp (t * ∑ x ∈ D, w x)) :=
        mul_le_mul_of_nonneg_left this nn
      _ = _ := by ring
  have all : ∑ D ∈ S.powerset, ∏ x ∈ D, (q x * Real.exp (t * w x)) =
      ∏ x ∈ S, (1 + q x * Real.exp (t * w x)) := (prod_one_add _).symm
  have each : ∀ x ∈ S, 1 + q x * Real.exp (t * w x) ≤
      (1 + q x) * Real.exp (q x * (Real.exp (t * w x) - 1)) := by
    intro x hx
    have a := Real.add_one_le_exp (q x * (Real.exp (t * w x) - 1))
    have b := hq x hx
    have c := one x hx
    have d : 0 ≤ q x * (Real.exp (t * w x) - 1) := mul_nonneg b (by linarith)
    have e := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ 1 + q x)
    nlinarith [mul_nonneg b d]
  calc ∑ D ∈ S.powerset.filter (fun D ↦ m ≤ ∑ x ∈ D, w x), ∏ x ∈ D, q x
      ≤ ∑ D ∈ S.powerset.filter (fun D ↦ m ≤ ∑ x ∈ D, w x),
          Real.exp (-(t * m)) * ∏ x ∈ D, (q x * Real.exp (t * w x)) := sum_le_sum step
    _ ≤ ∑ D ∈ S.powerset, Real.exp (-(t * m)) * ∏ x ∈ D, (q x * Real.exp (t * w x)) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D hD _ ↦ ?_
        rw [mem_powerset] at hD
        refine mul_nonneg (Real.exp_pos _).le (prod_nonneg fun x hx ↦ ?_)
        exact mul_nonneg (hq x (hD hx)) (Real.exp_pos _).le
    _ = Real.exp (-(t * m)) * ∏ x ∈ S, (1 + q x * Real.exp (t * w x)) := by
        rw [← mul_sum, all]
    _ ≤ Real.exp (-(t * m)) *
          ∏ x ∈ S, ((1 + q x) * Real.exp (q x * (Real.exp (t * w x) - 1))) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun x hx ↦ ?_) each) (Real.exp_pos _).le
        exact add_nonneg zero_le_one (mul_nonneg (hq x hx) (Real.exp_pos _).le)
    _ = _ := by
        rw [prod_mul_distrib, ← Real.exp_sum, sub_eq_add_neg, Real.exp_add]
        ring

/-- The sets of total size below `m` carry at least the rest. -/
theorem le_sum_small (hq : ∀ x ∈ S, 0 ≤ q x) (hw : ∀ x ∈ S, 0 ≤ w x) (ht : 0 ≤ t) (m : ℝ) :
    (1 - Real.exp (∑ x ∈ S, q x * (Real.exp (t * w x) - 1) - t * m)) * ∏ x ∈ S, (1 + q x) ≤
      ∑ D ∈ S.powerset.filter (fun D ↦ ∑ x ∈ D, w x < m), ∏ x ∈ D, q x := by
  have big := sum_large_le hq hw ht m
  have split := sum_filter_add_sum_filter_not S.powerset (fun D ↦ m ≤ ∑ x ∈ D, w x)
    fun D ↦ ∏ x ∈ D, q x
  rw [← prod_one_add] at split
  have e : S.powerset.filter (fun D ↦ ¬m ≤ ∑ x ∈ D, w x) =
      S.powerset.filter fun D ↦ ∑ x ∈ D, w x < m :=
    filter_congr fun D _ ↦ not_le
  rw [e] at split
  rw [sub_mul, one_mul]
  linarith

end ColdIsing.Stepped
