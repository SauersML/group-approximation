/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Weights.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy of finitely many weights

`L w` is the entropy of the weights `w a ≥ 0`, multiplied by their sum: `∑ w a log (W / w a)`, where `W` is the
sum.  For the measures of the parts of a set `A` this is the measure of `A` times the entropy inside `A`.

Everything follows from Gibbs' inequality `L_le_of_weights`:

* `L_le_card`: at most `W log n` if only `n` weights are not `0`;
* `L_add_ge` and `L_add_le`: adding two systems of weights loses nothing, and gains at most one bit;
* `L_prod_le`: the entropy of a pair is at most the sum of the two entropies;
* `L_map_le`: coarser weights have less entropy.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open Real Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The entropy of the weights `w`, times their sum. -/
noncomputable def L (w : α → ℝ) : ℝ := ∑ a, negMulLog (w a) - negMulLog (∑ a, w a)

theorem gibbs_term {t W q : ℝ} (ht : 0 < t) (hW : 0 < W) (hq : 0 < q) :
    negMulLog t + t * log W + t * log q ≤ W * q - t := by
  have h1 := log_le_sub_one_of_pos (div_pos (mul_pos hW hq) ht)
  rw [log_div (mul_pos hW hq).ne' ht.ne', log_mul hW.ne' hq.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have h3 : t * (W * q / t - 1) = W * q / t * t - t := by ring
  rw [h3, div_mul_cancel₀ _ ht.ne'] at h2
  have h4 : negMulLog t + t * log W + t * log q = t * (log W + log q - log t) := by
    rw [negMulLog]
    ring
  rw [h4]
  exact h2

/-- **Gibbs' inequality.** -/
theorem L_le_of_weights {w q : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1)
    (hpos : ∀ a, w a ≠ 0 → q a ≠ 0) : L w ≤ -∑ a, w a * log (q a) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ a, w a := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact sum_nonneg fun a _ => hw a
  have key : ∀ a, negMulLog (w a) + w a * log W + w a * log (q a) ≤ W * q a - w a := by
    intro a
    by_cases h : w a = 0
    · rw [h, negMulLog_zero, zero_mul, zero_mul, add_zero, add_zero, sub_zero]
      exact mul_nonneg hW0 (hq a)
    · have h1 : 0 < w a := lt_of_le_of_ne (hw a) (Ne.symm h)
      have h2 : 0 < W := by
        rw [hW]
        exact lt_of_lt_of_le h1 (single_le_sum (fun b _ => hw b) (mem_univ a))
      exact gibbs_term h1 h2 (lt_of_le_of_ne (hq a) (Ne.symm (hpos a h)))
  have h1 := sum_le_sum fun a (_ : a ∈ univ) => key a
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← hW] at h1
  have h2 : W * ∑ a, q a ≤ W * 1 := mul_le_mul_of_nonneg_left hsum hW0
  have h3 : negMulLog W = -(W * log W) := by
    rw [negMulLog]
    ring
  rw [L, ← hW, h3]
  linarith

theorem neg_mul_log_div {t S : ℝ} (h : t ≠ 0 → S ≠ 0) : -(t * log (t / S)) = negMulLog t + t * log S := by
  by_cases ht : t = 0
  · rw [ht, negMulLog_zero, zero_mul, zero_mul, neg_zero, add_zero]
  · rw [log_div ht (h ht), negMulLog]
    ring

theorem sum_ne_zero_of_ne {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {a : α} (h : w a ≠ 0) : ∑ a, w a ≠ 0 :=
  (lt_of_lt_of_le (lt_of_le_of_ne (hw a) (Ne.symm h)) (single_le_sum (fun b _ => hw b) (mem_univ a))).ne'

theorem L_eq {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) : L w = -∑ a, w a * log (w a / ∑ b, w b) := by
  rw [← sum_neg_distrib, sum_congr rfl fun a _ => neg_mul_log_div (t := w a) fun h => sum_ne_zero_of_ne hw h,
    sum_add_distrib, ← sum_mul, L]
  have h3 : negMulLog (∑ a, w a) = -((∑ a, w a) * log (∑ a, w a)) := by
    rw [negMulLog]
    ring
  rw [h3, sub_neg_eq_add]

omit [Fintype α] in
theorem negMulLog_sum_le (s : Finset α) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    negMulLog (∑ a ∈ s, w a) ≤ ∑ a ∈ s, negMulLog (w a) := by
  have key : ∀ a ∈ s, w a * -log (∑ a ∈ s, w a) ≤ negMulLog (w a) := by
    intro a ha
    by_cases h : w a = 0
    · rw [h, negMulLog_zero, zero_mul]
    · have h1 : 0 < w a := lt_of_le_of_ne (hw a) (Ne.symm h)
      have h2 : log (w a) ≤ log (∑ a ∈ s, w a) := log_le_log h1 (single_le_sum (fun b _ => hw b) ha)
      have h3 := mul_le_mul_of_nonneg_left (neg_le_neg h2) h1.le
      have h4 : negMulLog (w a) = w a * -log (w a) := by
        rw [negMulLog]
        ring
      rw [h4]
      exact h3
  have h1 := sum_le_sum key
  rw [← sum_mul] at h1
  have h2 : negMulLog (∑ a ∈ s, w a) = (∑ a ∈ s, w a) * -log (∑ a ∈ s, w a) := by
    rw [negMulLog]
    ring
  rw [h2]
  exact h1

theorem L_nonneg {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) : 0 ≤ L w := sub_nonneg.2 (negMulLog_sum_le univ hw)

theorem L_zero : L (fun _ : α => (0 : ℝ)) = 0 := by
  rw [L, sum_const_zero, negMulLog_zero, sum_const_zero, sub_zero]

/-- If only the weights in `s` are not `0`, the entropy is at most the logarithm of the size of `s`. -/
theorem L_le_card {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (s : Finset α) (hs : ∀ a, a ∉ s → w a = 0) :
    L w ≤ (∑ a, w a) * log (s.card : ℝ) := by
  classical
  have h1 : ∀ a, w a ≠ 0 → a ∈ s := fun a h => by
    by_contra h'
    exact h (hs a h')
  have h2 : L w ≤ -∑ a, w a * log (if a ∈ s then (s.card : ℝ)⁻¹ else 0) :=
    L_le_of_weights (q := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0) hw
    (fun a => by
      show (0 : ℝ) ≤ if a ∈ s then (s.card : ℝ)⁻¹ else 0
      split_ifs
      · positivity
      · exact le_refl 0)
    (by
      show ∑ a, (if a ∈ s then (s.card : ℝ)⁻¹ else 0) ≤ 1
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_inv_le_one)
    (fun a h => by
      have h3 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem (h1 a h))
      show (if a ∈ s then (s.card : ℝ)⁻¹ else 0) ≠ 0
      rw [ite_eq_left (h1 a h)]
      exact inv_ne_zero h3)
  refine h2.trans (le_of_eq ?_)
  rw [← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : w a = 0
  · rw [h, zero_mul, zero_mul, neg_zero]
  · rw [ite_eq_left (h1 a h), log_inv]
    ring

/-- Two systems of weights: together at least the sum of the entropies. -/
theorem L_add_ge {u v : α → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    L u + L v ≤ L fun a => u a + v a := by
  have huv : ∀ a, 0 ≤ u a + v a := fun a => add_nonneg (hu a) (hv a)
  have hq : ∀ a, 0 ≤ (u a + v a) / ∑ b, (u b + v b) := fun a =>
    div_nonneg (huv a) (sum_nonneg fun b _ => huv b)
  have hsum : ∑ a, (u a + v a) / ∑ b, (u b + v b) ≤ 1 := by
    rw [← sum_div]
    exact div_self_le_one _
  have hne : ∀ a, u a + v a ≠ 0 → (u a + v a) / ∑ b, (u b + v b) ≠ 0 := fun a h =>
    div_ne_zero h (sum_ne_zero_of_ne huv h)
  have h1 := L_le_of_weights hu hq hsum fun a h =>
    hne a (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hu a) (Ne.symm h)) (hv a)).ne'
  have h2 := L_le_of_weights hv hq hsum fun a h =>
    hne a (add_pos_of_nonneg_of_pos (hu a) (lt_of_le_of_ne (hv a) (Ne.symm h))).ne'
  rw [L_eq huv]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← neg_add, ← sum_add_distrib]
  refine congrArg Neg.neg (sum_congr rfl fun a _ => ?_)
  ring

theorem mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * log x ≤ x * log (x + y) := by
  by_cases h : x = 0
  · rw [h, zero_mul, zero_mul]
  · have h1 : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    exact mul_le_mul_of_nonneg_left (log_le_log h1 (by linarith)) hx

theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) ≤ negMulLog x + negMulLog y := by
  have h1 := mul_log_le hx hy
  have h2 := mul_log_le hy hx
  rw [add_comm y x] at h2
  rw [negMulLog, negMulLog, negMulLog]
  have h3 : -(x + y) * log (x + y) = -(x * log (x + y)) - y * log (x + y) := by ring
  rw [h3]
  linarith

/-- Two weights: one bit. -/
theorem two_weights {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (h : U + V ≤ 1) :
    negMulLog U + negMulLog V ≤ negMulLog (U + V) + log 2 := by
  have h1 : negMulLog U + negMulLog V - negMulLog (U + V) ≤ -(U * log 2⁻¹ + V * log 2⁻¹) := by
    have h := L_le_of_weights (w := fun b : Bool => bif b then U else V) (q := fun _ => (2 : ℝ)⁻¹)
      (fun b => by
        cases b
        · exact hV
        · exact hU)
      (fun _ => inv_nonneg.2 zero_le_two)
      (by
        rw [Fintype.sum_bool]
        norm_num)
      fun _ _ => inv_ne_zero two_ne_zero
    rw [L, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
    exact h
  rw [log_inv] at h1
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h3 : (U + V) * log 2 ≤ 1 * log 2 := mul_le_mul_of_nonneg_right h h2
  linarith

/-- Two systems of weights: together at most one bit more than the sum of the entropies. -/
theorem L_add_le {u v : α → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (h : ∑ a, u a + ∑ a, v a ≤ 1) :
    L (fun a => u a + v a) ≤ L u + L v + log 2 := by
  have h1 := sum_le_sum fun a (_ : a ∈ univ) => negMulLog_add_le (hu a) (hv a)
  have h2 := two_weights (sum_nonneg fun a (_ : a ∈ univ) => hu a) (sum_nonneg fun a (_ : a ∈ univ) => hv a) h
  rw [sum_add_distrib] at h1
  rw [L, L, L, sum_add_distrib]
  linarith

/-- The entropy of a pair is at most the sum of the entropies. -/
theorem L_prod_le {w : α × β → ℝ} (hw : ∀ p, 0 ≤ w p) :
    L w ≤ L (fun a => ∑ b, w (a, b)) + L fun b => ∑ a, w (a, b) := by
  obtain ⟨m, hm⟩ : ∃ m : α → ℝ, m = fun a => ∑ b, w (a, b) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : β → ℝ, n = fun b => ∑ a, w (a, b) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p, w p := ⟨_, rfl⟩
  have hmS : ∑ a, m a = S := by rw [hS, hm, Fintype.sum_prod_type]
  have hnS : ∑ b, n b = S := by rw [hS, hn, Fintype.sum_prod_type_right]
  have hm0 : ∀ a, 0 ≤ m a := fun a => by
    rw [hm]
    exact sum_nonneg fun b _ => hw (a, b)
  have hn0 : ∀ b, 0 ≤ n b := fun b => by
    rw [hn]
    exact sum_nonneg fun a _ => hw (a, b)
  have hS0 : 0 ≤ S := by
    rw [← hmS]
    exact sum_nonneg fun a _ => hm0 a
  have hma : ∀ a b, w (a, b) ≠ 0 → m a ≠ 0 := fun a b h => by
    rw [hm]
    exact sum_ne_zero_of_ne (w := fun b => w (a, b)) (fun b => hw (a, b)) h
  have hnb : ∀ a b, w (a, b) ≠ 0 → n b ≠ 0 := fun a b h => by
    rw [hn]
    exact sum_ne_zero_of_ne (w := fun a => w (a, b)) (fun a => hw (a, b)) h
  have hS1 : ∀ p, w p ≠ 0 → S ≠ 0 := fun p h => by
    rw [hS]
    exact sum_ne_zero_of_ne hw h
  have h1 : L w ≤ -∑ p : α × β, w p * log (m p.1 / S * (n p.2 / S)) :=
    L_le_of_weights (q := fun p : α × β => m p.1 / S * (n p.2 / S)) hw
    (fun p => mul_nonneg (div_nonneg (hm0 p.1) hS0) (div_nonneg (hn0 p.2) hS0))
    (by
      rw [Fintype.sum_prod_type]
      show ∑ a, ∑ b, m a / S * (n b / S) ≤ 1
      have h2 : ∀ a, ∑ b, m a / S * (n b / S) = m a / S * (S / S) := fun a => by
        rw [← mul_sum, ← sum_div, hnS]
      rw [sum_congr rfl fun a _ => h2 a, ← sum_mul, ← sum_div, hmS]
      exact (mul_le_of_le_one_left (div_nonneg hS0 hS0) (div_self_le_one S)).trans (div_self_le_one S))
    fun p h => mul_ne_zero (div_ne_zero (hma p.1 p.2 h) (hS1 p h)) (div_ne_zero (hnb p.1 p.2 h) (hS1 p h))
  have h3 : ∀ p : α × β, w p * log (m p.1 / S * (n p.2 / S))
      = w p * log (m p.1 / S) + w p * log (n p.2 / S) := fun p => by
    by_cases h : w p = 0
    · rw [h, zero_mul, zero_mul, zero_mul, add_zero]
    · rw [log_mul (div_ne_zero (hma p.1 p.2 h) (hS1 p h)) (div_ne_zero (hnb p.1 p.2 h) (hS1 p h)), mul_add]
  have h4 : ∑ p : α × β, w p * log (m p.1 / S) = ∑ a, m a * log (m a / S) := by
    rw [Fintype.sum_prod_type]
    show ∑ a, ∑ b, w (a, b) * log (m a / S) = _
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, hm]
  have h5 : ∑ p : α × β, w p * log (n p.2 / S) = ∑ b, n b * log (n b / S) := by
    rw [Fintype.sum_prod_type_right]
    show ∑ b, ∑ a, w (a, b) * log (n b / S) = _
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul, hn]
  rw [← hm, ← hn, L_eq hm0, L_eq hn0, hmS, hnS]
  refine h1.trans (le_of_eq ?_)
  rw [sum_congr rfl fun p _ => h3 p, sum_add_distrib, h4, h5, neg_add]

/-- Coarser weights have less entropy. -/
theorem L_map_le [DecidableEq β] (g : α → β) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    L (fun b => ∑ a with g a = b, w a) ≤ L w := by
  have h1 : ∑ b, ∑ a with g a = b, w a = ∑ a, w a := sum_fiberwise univ g w
  have h2 : ∑ b, ∑ a with g a = b, negMulLog (w a) = ∑ a, negMulLog (w a) :=
    sum_fiberwise univ g fun a => negMulLog (w a)
  rw [L, L, h1, ← h2]
  exact sub_le_sub_right (sum_le_sum fun b _ => negMulLog_sum_le _ hw) _

end NaiveEntropy
