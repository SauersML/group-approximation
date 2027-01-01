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

/-- **Union bound.**  The sets which are small for every one of the sizes `w j` carry at least
the weight of all sets, up to the sum of the losses. -/
theorem le_sum_forall_small {ι : Type*} (J : Finset ι) (w : ι → α → ℝ) (m : ι → ℝ)
    (hq : ∀ x ∈ S, 0 ≤ q x) (hw : ∀ j ∈ J, ∀ x ∈ S, 0 ≤ w j x) (ht : 0 ≤ t) :
    (1 - ∑ j ∈ J, Real.exp (∑ x ∈ S, q x * (Real.exp (t * w j x) - 1) - t * m j)) *
        ∏ x ∈ S, (1 + q x) ≤
      ∑ D ∈ S.powerset.filter (fun D ↦ ∀ j ∈ J, ∑ x ∈ D, w j x < m j), ∏ x ∈ D, q x := by
  have nn : ∀ D ∈ S.powerset, 0 ≤ ∏ x ∈ D, q x := fun D hD ↦
    prod_nonneg fun x hx ↦ hq x (mem_powerset.1 hD hx)
  have split := sum_filter_add_sum_filter_not S.powerset
    (fun D ↦ ∀ j ∈ J, ∑ x ∈ D, w j x < m j) fun D ↦ ∏ x ∈ D, q x
  rw [← prod_one_add] at split
  have union : ∑ D ∈ S.powerset.filter (fun D ↦ ¬∀ j ∈ J, ∑ x ∈ D, w j x < m j),
        ∏ x ∈ D, q x ≤
      ∑ j ∈ J, ∑ D ∈ S.powerset.filter (fun D ↦ m j ≤ ∑ x ∈ D, w j x), ∏ x ∈ D, q x := by
    have each : ∀ D ∈ S.powerset.filter (fun D ↦ ¬∀ j ∈ J, ∑ x ∈ D, w j x < m j),
        ∏ x ∈ D, q x ≤
          ∑ j ∈ J, if m j ≤ ∑ x ∈ D, w j x then ∏ x ∈ D, q x else 0 := by
      intro D hD
      obtain ⟨sub, bad⟩ := mem_filter.1 hD
      push Not at bad
      obtain ⟨j, hj, big⟩ := bad
      refine le_trans (by rw [if_pos big]) (single_le_sum (f := fun j ↦
        if m j ≤ ∑ x ∈ D, w j x then ∏ x ∈ D, q x else 0) (fun i _ ↦ ?_) hj)
      split_ifs
      · exact nn D sub
      · exact le_rfl
    refine (sum_le_sum each).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ ↦ ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun D hD _ ↦ ?_).trans_eq (sum_filter _ _).symm
    split_ifs
    · exact nn D hD
    · exact le_rfl
  have each := sum_le_sum fun j (hj : j ∈ J) ↦ sum_large_le hq (hw j hj) ht (m j)
  rw [← sum_mul] at each
  rw [sub_mul, one_mul]
  linarith

/-- **Losses add over the factors of a product.** -/
theorem le_prod_of_losses {ι : Type*} (l : List ι) (f g e : ι → ℝ) (he : ∀ i ∈ l, 0 ≤ e i)
    (hf : ∀ i ∈ l, 0 ≤ f i) (hg : ∀ i ∈ l, 0 ≤ g i) (h : ∀ i ∈ l, (1 - e i) * f i ≤ g i) :
    (1 - (l.map e).sum) * (l.map f).prod ≤ (l.map g).prod := by
  have nn : ∀ k : List ι, (∀ i ∈ k, 0 ≤ f i) → 0 ≤ (k.map f).prod := by
    intro k hk
    refine List.prod_nonneg fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hk i hi
  induction l with
  | nil => simp
  | cons i l ih =>
    have tail : ∀ j ∈ l, j ∈ i :: l := fun j hj ↦ List.mem_cons_of_mem _ hj
    have hi : i ∈ i :: l := List.mem_cons_self
    have rest := ih (fun j hj ↦ he j (tail j hj)) (fun j hj ↦ hf j (tail j hj))
      (fun j hj ↦ hg j (tail j hj)) (fun j hj ↦ h j (tail j hj))
    have G : 0 ≤ (l.map g).prod := by
      refine List.prod_nonneg fun x hx ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hg j (tail j hj)
    have F := nn l fun j hj ↦ hf j (tail j hj)
    have E : 0 ≤ (l.map e).sum := by
      refine List.sum_nonneg fun x hx ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact he j (tail j hj)
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.prod_cons,
      List.prod_cons]
    by_cases c : 0 ≤ 1 - e i - (l.map e).sum
    · have a : 0 ≤ 1 - e i := by linarith
      have b : 0 ≤ 1 - (l.map e).sum := by linarith [he i hi]
      have d : 1 - (e i + (l.map e).sum) ≤ (1 - e i) * (1 - (l.map e).sum) := by
        nlinarith [mul_nonneg (he i hi) E]
      calc (1 - (e i + (l.map e).sum)) * (f i * (l.map f).prod)
          ≤ (1 - e i) * (1 - (l.map e).sum) * (f i * (l.map f).prod) :=
            mul_le_mul_of_nonneg_right d (mul_nonneg (hf i hi) F)
        _ = ((1 - e i) * f i) * ((1 - (l.map e).sum) * (l.map f).prod) := by ring
        _ ≤ g i * (l.map g).prod :=
            mul_le_mul (h i hi) rest (mul_nonneg b F) (hg i hi)
    · have z : (1 - (e i + (l.map e).sum)) * (f i * (l.map f).prod) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (hf i hi) F)
      exact z.trans (mul_nonneg (hg i hi) G)

/-- **The weights, tilted by half of their decay, sum to the relevance.** -/
theorem sum_tilted_le {S : Finset α} {q n k : α → ℝ} {c Y : ℝ} (hc : 0 ≤ c)
    (hk : ∀ x ∈ S, 0 ≤ k x) (hn : ∀ x ∈ S, 0 ≤ n x)
    (hq : ∀ x ∈ S, q x ≤ 2 * (Real.exp (-(c / 2) * k x) * n x) *
      Real.exp (2 * (Real.exp (-(c / 2) * k x) * n x)))
    (hY : ∑ x ∈ S, Real.exp (-(c / 4) * k x) * n x ≤ Y) :
    ∑ x ∈ S, q x * Real.exp (c / 4 * k x) ≤ 2 * Y * Real.exp (2 * Y) := by
  have term : ∀ x ∈ S, 0 ≤ Real.exp (-(c / 4) * k x) * n x := fun x hx ↦
    mul_nonneg (Real.exp_pos _).le (hn x hx)
  have each : ∀ x ∈ S, q x * Real.exp (c / 4 * k x) ≤
      2 * Real.exp (2 * Y) * (Real.exp (-(c / 4) * k x) * n x) := by
    intro x hx
    have one := (single_le_sum term hx).trans hY
    have half : Real.exp (-(c / 2) * k x) * n x ≤ Real.exp (-(c / 4) * k x) * n x := by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hn x hx)
      have := mul_nonneg (show 0 ≤ c / 4 by linarith) (hk x hx)
      linarith
    have tilt : Real.exp (-(c / 2) * k x) * n x * Real.exp (c / 4 * k x) =
        Real.exp (-(c / 4) * k x) * n x := by
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      ring_nf
    refine (mul_le_mul_of_nonneg_right (hq x hx) (Real.exp_pos _).le).trans ?_
    have e : Real.exp (2 * (Real.exp (-(c / 2) * k x) * n x)) ≤ Real.exp (2 * Y) :=
      Real.exp_le_exp.2 (by linarith)
    calc 2 * (Real.exp (-(c / 2) * k x) * n x) *
          Real.exp (2 * (Real.exp (-(c / 2) * k x) * n x)) * Real.exp (c / 4 * k x)
        = 2 * Real.exp (2 * (Real.exp (-(c / 2) * k x) * n x)) *
            (Real.exp (-(c / 2) * k x) * n x * Real.exp (c / 4 * k x)) := by ring
      _ ≤ 2 * Real.exp (2 * Y) * (Real.exp (-(c / 4) * k x) * n x) := by
          rw [tilt]
          exact mul_le_mul_of_nonneg_right (by linarith) (term x hx)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 * Real.exp (2 * Y) from by positivity)
  exact this.trans_eq (by ring)

end ColdIsing.Stepped
