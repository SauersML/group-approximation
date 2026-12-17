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
# Walks on powers of `ℤ`

The lazy walk on `ℤ` with steps `1, 0, 0, -1` (each with weight a quarter) is at the place `x` after
`n` steps with probability `(2n).choose (n + x) / 4^n`. So `d` independent copies return with
probability `c n = (centralBinom n / 4^n)^d`. This is at least `1 / (2n)^d`, and for large `d` the
sum of all `n * c n` is as small as one likes (`exists_slow`).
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

theorem prob_prod_one {G H : Type*} [Group G] [Group H] (L : Law G) (K : Law H) (n : ℕ) :
    (L.prod K).prob n 1 = L.prob n 1 * K.prob n 1 := L.prob_prod K n 1 1

/-- For each `m`, the independent walks on `m + 1` copies of `ℤ` together are back at time `n` with
probability `ret n ^ (m + 1)`. -/
theorem exists_lat (m : ℕ) : ∃ (Z : Type) (_ : Group Z) (L : Law Z), L.Symm ∧ L.Full ∧
    ∀ n, L.prob n 1 = ret n ^ (m + 1) := by
  induction m with
  | zero =>
    exact ⟨Multiplicative ℤ, _, lat₁, lat₁_symm, lat₁_full, fun n => by
      rw [lat₁_prob_one, zero_add, pow_one]⟩
  | succ m ih =>
    obtain ⟨Z, _, L, h1, h2, h3⟩ := ih
    exact ⟨Z × Multiplicative ℤ, _, L.prod lat₁, h1.prod lat₁_symm, h2.prod lat₁_full, fun n => by
      rw [prob_prod_one, h3, lat₁_prob_one, pow_succ (ret n) (m + 1)]⟩

theorem ret_pow_le (n : ℕ) : ret n ^ 6 * (2 * n + 1) ^ 3 ≤ 1 := by
  have h1 : ret n ^ 6 * (2 * n + 1) ^ 3 = (ret n ^ 2 * (2 * n + 1)) ^ 3 := by ring
  rw [h1]
  exact pow_le_one₀ (mul_nonneg (sq_nonneg _) (by positivity)) (ret_sq_le n)

theorem ret_sum_le (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * ret k ^ 6 ≤ 1 / 4 - 1 / (4 * (2 * n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ret_pow_le (n + 1)
    push_cast at h1 ⊢
    have h2 : (0 : ℝ) < 2 * n + 1 := by positivity
    have h3 : (0 : ℝ) < 2 * (n + 1) + 1 := by positivity
    have h4 : ret (n + 1) ^ 6 ≤ 1 / (2 * (n + 1) + 1) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; exact h1
    have h5 : ((n : ℝ) + 1) * ret (n + 1) ^ 6 ≤ (n + 1) * (1 / (2 * (n + 1) + 1) ^ 3) :=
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

theorem ret_term_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ret k ^ 6 :=
  mul_nonneg (Nat.cast_nonneg k) (by positivity)

theorem ret_sum_le' (n : ℕ) : ∑ k ∈ range n, (k : ℝ) * ret k ^ 6 ≤ 1 / 4 := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
    fun k _ _ => ret_term_nonneg k).trans ((ret_sum_le n).trans ?_)
  have h : (0 : ℝ) ≤ 1 / (4 * (2 * n + 1)) := by positivity
  linarith

theorem ret_summable : Summable fun k : ℕ => (k : ℝ) * ret k ^ 6 :=
  summable_of_sum_range_le ret_term_nonneg ret_sum_le'

theorem ret_tsum_le : ∑' k : ℕ, (k : ℝ) * ret k ^ 6 ≤ 1 / 4 :=
  Real.tsum_le_of_sum_range_le ret_term_nonneg ret_sum_le'

/-- A group with a symmetric lazy walk whose return probabilities are small, the sum of `k` times
the one at time `k` being at most `5 / 6 * θ`, but do not decay exponentially. -/
structure Slow (θ : ℝ) where
  /-- the group -/
  Z : Type
  [grp : Group Z]
  /-- the walk -/
  law : Law Z
  /-- the exponent in the lower bound -/
  d : ℕ
  pos : 0 < θ
  symm : law.Symm
  full : law.Full
  ge : ∀ n : ℕ, 0 < n → (1 / (2 * (n : ℝ))) ^ d ≤ law.prob n 1
  summable : Summable fun k : ℕ => (k : ℝ) * law.prob k 1
  tsum_le : ∑' k : ℕ, (k : ℝ) * law.prob k 1 ≤ 5 / 6 * θ

attribute [instance] Slow.grp

/-- Many independent walks on `ℤ` are such a walk, for each `θ > 0`. -/
theorem exists_slow {θ : ℝ} (hθ : 0 < θ) : Nonempty (Slow θ) := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨Z, _, L, h1, h2, h3⟩ := exists_lat (2 * m + 5)
  have h4 : ∀ k : ℕ, (k : ℝ) * L.prob k 1 ≤ (1 / 3 : ℝ) ^ m * ((k : ℝ) * ret k ^ 6) := by
    intro k
    have e : (k : ℝ) * ret k ^ (2 * m + 5 + 1) = (ret k ^ 2) ^ m * ((k : ℝ) * ret k ^ 6) := by
      rw [← pow_mul (ret k) 2 m]; ring
    rw [h3, e]
    rcases Nat.eq_zero_or_pos k with h | hk
    · simp [h]
    · have h5 := ret_sq_le k
      have h6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h7 : ret k ^ 2 ≤ 1 / 3 := by
        nlinarith [mul_nonneg (sq_nonneg (ret k)) (sub_nonneg.2 h6)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h7 m) (ret_term_nonneg k)
  have h8 : ∀ k : ℕ, 0 ≤ (k : ℝ) * L.prob k 1 := fun k =>
    mul_nonneg (Nat.cast_nonneg k) (L.prob_nonneg k 1)
  have h9 := ret_summable.mul_left ((1 / 3 : ℝ) ^ m)
  have h10 := Summable.of_nonneg_of_le h8 h4 h9
  have h11 : ∀ n : ℕ, 0 < n → (1 / (2 * (n : ℝ))) ^ (2 * m + 5 + 1) ≤ L.prob n 1 := by
    intro n hn
    rw [h3]
    exact pow_le_pow_left₀ (by positivity) (ret_ge hn) _
  have h12 : ∑' k : ℕ, (k : ℝ) * L.prob k 1 ≤ 5 / 6 * θ :=
    calc ∑' k : ℕ, (k : ℝ) * L.prob k 1 ≤ ∑' k : ℕ, (1 / 3 : ℝ) ^ m * ((k : ℝ) * ret k ^ 6) :=
          h10.tsum_le_tsum h4 h9
      _ = (1 / 3 : ℝ) ^ m * ∑' k : ℕ, (k : ℝ) * ret k ^ 6 := tsum_mul_left
      _ ≤ (1 / 3 : ℝ) ^ m * (1 / 4) := mul_le_mul_of_nonneg_left ret_tsum_le (by positivity)
      _ ≤ 5 / 6 * θ := by linarith
  exact ⟨{ Z := Z, law := L, d := 2 * m + 5 + 1, pos := hθ, symm := h1, full := h2, ge := h11,
           summable := h10, tsum_le := h12 }⟩

namespace Slow

variable {θ : ℝ} (E : Slow θ)

theorem term_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * E.law.prob k 1 :=
  mul_nonneg (Nat.cast_nonneg k) (E.law.prob_nonneg k 1)

theorem summable' : Summable fun k : ℕ => E.law.prob k 1 := by
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun k => E.law.prob_nonneg _ 1) (fun k => ?_)
    ((summable_nat_add_iff 1).2 E.summable)
  have h : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  exact le_mul_of_one_le_left (E.law.prob_nonneg _ 1) h

end Slow

end RatioLimit
