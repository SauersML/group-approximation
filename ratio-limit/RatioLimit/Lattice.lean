/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.Bridge
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# A walk on `ℤ^6`

The lazy walk on `ℤ` with steps `1, 0, 0, -1` (each with weight a quarter) is at the place `x` after
`n` steps with probability `(2n).choose (n + x) / 4^n`. Six independent copies return with probability
`c n = (centralBinom n / 4^n)^6`, and `1 / (2n)^6 ≤ c n ≤ 1 / (2n+1)^3`.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

/-- Binomial coefficients with an integer below. -/
def bin (m : ℕ) (j : ℤ) : ℝ := if 0 ≤ j then (m.choose j.toNat : ℝ) else 0

theorem bin_succ (m : ℕ) (j : ℤ) : bin (m + 1) j = bin m j + bin m (j - 1) := by
  unfold bin
  rcases lt_trichotomy j 0 with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · subst h; simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨(j - 1).toNat, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
    have h2 : ((k : ℤ) + 1 - 1).toNat = k := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    push_cast; ring

/-- The numbers `1` and `0`. -/
def bit (b : Bool) : ℤ := cond b 1 0

/-- The lazy walk on the integers. -/
noncomputable def lat₁ : Law (Multiplicative ℤ) where
  ι := Bool × Bool
  w _ := 1 / 4
  g b := Multiplicative.ofAdd (bit b.1 - bit b.2)
  w_pos _ := by norm_num
  w_sum := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num

theorem lat₁_prob (n : ℕ) (x : ℤ) :
    lat₁.prob n (Multiplicative.ofAdd x) = bin (2 * n) (n + x) / 4 ^ n := by
  induction n generalizing x with
  | zero =>
    rw [Law.prob_zero, bin]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [dirac_of_ne fun h2 => h.ne (ofAdd_eq_one.1 h2)]
      rw [ite_eq_right (by push_cast; omega), zero_div]
    · subst h; simp
    · rw [dirac_of_ne fun h2 => h.ne' (ofAdd_eq_one.1 h2)]
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k + 1 := ⟨(x - 1).toNat, by omega⟩
      have h1 : (((0 : ℕ) : ℤ) + ((k : ℤ) + 1)).toNat = k + 1 := by push_cast; omega
      rw [h1]; simp
  | succ n ih =>
    have h0 : lat₁.prob (n + 1) (Multiplicative.ofAdd x) = ∑ b : Bool × Bool,
        1 / 4 * (bin (2 * n) (n + (-(bit b.1 - bit b.2) + x)) / 4 ^ n) := by
      rw [Law.prob_succ]
      exact Finset.sum_congr rfl fun (b : Bool × Bool) _ =>
        congrArg (fun r : ℝ => 1 / 4 * r) (ih (-(bit b.1 - bit b.2) + x))
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have h3 : ((n + 1 : ℕ) : ℤ) + x - 1 = n + x := by push_cast; ring
    have h4 : ((n + 1 : ℕ) : ℤ) + x = n + (1 + x) := by push_cast; ring
    have h5 : (n : ℤ) + x - 1 = n + (-1 + x) := by ring
    rw [h0, h2, bin_succ, bin_succ, h3, bin_succ, h5, h4, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    have h7 : -(bit true - bit true) + x = x := by simp [bit]
    have h8 : -(bit true - bit false) + x = -1 + x := by simp [bit]
    have h9 : -(bit false - bit true) + x = 1 + x := by simp [bit]
    have h10 : -(bit false - bit false) + x = x := by simp [bit]
    simp only [h7, h8, h9, h10]
    rw [pow_succ]
    ring

theorem lat₁_symm : lat₁.Symm := by
  refine ⟨Equiv.prodComm Bool Bool, fun b => ⟨rfl, ?_⟩⟩
  show Multiplicative.ofAdd (bit b.2 - bit b.1) = (Multiplicative.ofAdd (bit b.1 - bit b.2))⁻¹
  rw [← ofAdd_neg, neg_sub]

theorem lat₁_full : lat₁.Full := by
  refine ⟨⟨(true, true), rfl⟩, ?_⟩
  rw [eq_top_iff]
  intro z _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Submonoid.closure (Set.range lat₁.g) :=
    Submonoid.subset_closure ⟨(true, false), rfl⟩
  have h2 : Multiplicative.ofAdd (-1 : ℤ) ∈ Submonoid.closure (Set.range lat₁.g) :=
    Submonoid.subset_closure ⟨(false, true), rfl⟩
  obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd z)
  · have h3 : z = Multiplicative.ofAdd (1 : ℤ) ^ n := by
      apply Multiplicative.toAdd.injective
      rw [h, toAdd_pow, toAdd_ofAdd]; simp
    rw [h3]; exact pow_mem h1 n
  · have h3 : z = Multiplicative.ofAdd (-1 : ℤ) ^ n := by
      apply Multiplicative.toAdd.injective
      rw [h, toAdd_pow, toAdd_ofAdd]; simp
    rw [h3]; exact pow_mem h2 n

/-- The chance of the walk on the integers to be back at time `n`. -/
noncomputable def ret (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

theorem lat₁_prob_one (n : ℕ) : lat₁.prob n 1 = ret n := by
  have h := lat₁_prob n 0
  rw [ofAdd_zero] at h
  rw [h, ret, Nat.centralBinom_eq_two_mul_choose, bin, add_zero, ite_eq_left (Int.natCast_nonneg n),
    Int.toNat_natCast]

theorem ret_nonneg (n : ℕ) : 0 ≤ ret n := by unfold ret; positivity

theorem ret_succ (n : ℕ) : ret (n + 1) * (2 * n + 2) = ret n * (2 * n + 1) := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold ret
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), pow_succ]
  linear_combination 2 * (4 : ℝ) ^ n * h

theorem ret_sq_le (n : ℕ) : ret n ^ 2 * (2 * n + 1) ≤ 1 := by
  induction n with
  | zero => simp [ret]
  | succ n ih =>
    have h := ret_succ n
    have h1 : (0 : ℝ) < (2 * n + 2) ^ 2 := by positivity
    have h2 : ret (n + 1) ^ 2 * (2 * n + 2) ^ 2 = ret n ^ 2 * (2 * n + 1) * (2 * n + 1) := by
      rw [← mul_pow, h]; ring
    push_cast
    refine le_of_mul_le_mul_right ?_ h1
    have h3 : (0 : ℝ) ≤ (2 * n + 1) * (2 * n + 3) := by positivity
    calc ret (n + 1) ^ 2 * (2 * (n + 1) + 1) * (2 * n + 2) ^ 2
        = ret (n + 1) ^ 2 * (2 * n + 2) ^ 2 * (2 * n + 3) := by ring
      _ = ret n ^ 2 * (2 * n + 1) * ((2 * n + 1) * (2 * n + 3)) := by rw [h2]; ring
      _ ≤ 1 * ((2 * n + 1) * (2 * n + 3)) := mul_le_mul_of_nonneg_right ih h3
      _ ≤ 1 * (2 * n + 2) ^ 2 := by nlinarith

theorem ret_ge {n : ℕ} (hn : 0 < n) : 1 / (2 * n) ≤ ret n := by
  have h : (4 : ℝ) ^ n ≤ 2 * n * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ret, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The group `ℤ^6`. -/
abbrev Z6 := ((Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ) ×
  ((Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ)

/-- Six independent copies of the walk on the integers. -/
noncomputable def lat : Law Z6 := ((lat₁.prod lat₁).prod lat₁).prod ((lat₁.prod lat₁).prod lat₁)

theorem prob_prod_one {G H : Type*} [Group G] [Group H] (L : Law G) (K : Law H) (n : ℕ) :
    (L.prod K).prob n 1 = L.prob n 1 * K.prob n 1 := L.prob_prod K n 1 1

theorem lat_prob (n : ℕ) : lat.prob n 1 = ret n ^ 6 := by
  rw [lat, prob_prod_one, prob_prod_one, prob_prod_one, lat₁_prob_one]; ring

theorem lat_symm : lat.Symm :=
  ((lat₁_symm.prod lat₁_symm).prod lat₁_symm).prod ((lat₁_symm.prod lat₁_symm).prod lat₁_symm)

theorem lat_full : lat.Full :=
  ((lat₁_full.prod lat₁_full).prod lat₁_full).prod ((lat₁_full.prod lat₁_full).prod lat₁_full)

theorem lat_ge {n : ℕ} (hn : 0 < n) : (1 / (2 * n)) ^ 6 ≤ lat.prob n 1 := by
  rw [lat_prob]
  exact pow_le_pow_left₀ (by positivity) (ret_ge hn) 6

theorem lat_le (n : ℕ) : lat.prob n 1 * (2 * n + 1) ^ 3 ≤ 1 := by
  rw [lat_prob]
  have h1 : ret n ^ 6 * (2 * n + 1) ^ 3 = (ret n ^ 2 * (2 * n + 1)) ^ 3 := by ring
  rw [h1]
  exact pow_le_one₀ (mul_nonneg (sq_nonneg _) (by positivity)) (ret_sq_le n)

theorem lat_sum_le (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * lat.prob k 1 ≤ 1 / 4 - 1 / (4 * (2 * n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := lat_le (n + 1)
    push_cast at h1 ⊢
    have h2 : (0 : ℝ) < 2 * n + 1 := by positivity
    have h3 : (0 : ℝ) < 2 * (n + 1) + 1 := by positivity
    have h4 : lat.prob (n + 1) 1 ≤ 1 / (2 * (n + 1) + 1) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; exact h1
    have h5 : ((n : ℝ) + 1) * lat.prob (n + 1) 1 ≤ (n + 1) * (1 / (2 * (n + 1) + 1) ^ 3) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : ((n : ℝ) + 1) * (1 / (2 * (n + 1) + 1) ^ 3) ≤
        1 / (4 * (2 * n + 1)) - 1 / (4 * (2 * (n + 1) + 1)) := by
      have h7 : 1 / (4 * (2 * (n : ℝ) + 1)) - 1 / (4 * (2 * (n + 1) + 1)) =
          1 / (2 * (2 * n + 1) * (2 * (n + 1) + 1)) := by
        field_simp; ring
      rw [h7, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h9 : ((n : ℝ) + 1) * (2 * (2 * n + 1)) ≤ (2 * (n + 1) + 1) ^ 2 := by nlinarith
      calc ((n : ℝ) + 1) * (2 * (2 * n + 1) * (2 * (n + 1) + 1))
          = ((n + 1) * (2 * (2 * n + 1))) * (2 * (n + 1) + 1) := by ring
        _ ≤ (2 * (n + 1) + 1) ^ 2 * (2 * (n + 1) + 1) := mul_le_mul_of_nonneg_right h9 h3.le
        _ = 1 * (2 * (n + 1) + 1) ^ 3 := by ring
    linarith

theorem lat_term_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * lat.prob k 1 :=
  mul_nonneg (Nat.cast_nonneg k) (lat.prob_nonneg k 1)

theorem lat_sum_le' (n : ℕ) : ∑ k ∈ range n, (k : ℝ) * lat.prob k 1 ≤ 1 / 4 := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
    fun k _ _ => lat_term_nonneg k).trans ((lat_sum_le n).trans ?_)
  have h : (0 : ℝ) ≤ 1 / (4 * (2 * n + 1)) := by positivity
  linarith

theorem lat_summable : Summable fun k : ℕ => (k : ℝ) * lat.prob k 1 :=
  summable_of_sum_range_le lat_term_nonneg lat_sum_le'

theorem lat_tsum_le : ∑' k : ℕ, (k : ℝ) * lat.prob k 1 ≤ 1 / 4 :=
  Real.tsum_le_of_sum_range_le lat_term_nonneg lat_sum_le'

theorem lat_summable' : Summable fun k : ℕ => lat.prob k 1 := by
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun k => lat.prob_nonneg _ 1) (fun k => ?_)
    ((summable_nat_add_iff 1).2 lat_summable)
  have h : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  exact le_mul_of_one_le_left (lat.prob_nonneg _ 1) h

end RatioLimit
