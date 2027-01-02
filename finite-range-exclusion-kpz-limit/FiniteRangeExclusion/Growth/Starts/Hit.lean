/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.Walk
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Walks with a small drift: the probability of a small interval

For the fair walk the probability to be at a given height after `n` steps is a binomial coefficient
over `2 ^ n`.  By Chebyshev's inequality the middle one is at least a constant over `√n`
(`central`), and the quotients of neighbours show that the others are at least half of it, up to a
distance of the order `√n` (`choose_ratio`).  Counting the heights in the interval gives
`fair_window`.  A small drift changes the probabilities by a bounded factor (`tilt_lower`).
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Walk

/-! ### The fair walk and binomial coefficients -/

theorem prob_zero : prob 0 = 1 / 2 := by
  rw [prob, Real.exp_zero, Real.cosh_zero, mul_one]

/-- The height is twice the number of steps up, minus the number of steps. -/
theorem rise_count (l : List Bool) : rise l = 2 * (l.count true : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil => simp [rise]
  | cons s l ih =>
    cases s with
    | true =>
      have e : (true :: l).count true = l.count true + 1 := by simp
      rw [rise_true, ih, e, List.length_cons]
      push_cast
      ring
    | false =>
      have e : (false :: l).count true = l.count true := by simp
      rw [rise_false, ih, e, List.length_cons]
      push_cast
      ring

theorem mean_count (n k : ℕ) :
    mean 0 n (fun l ↦ if l.count true = k then 1 else 0) = (n.choose k : ℝ) / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [mean]
    | succ k => simp [mean]
  | succ n ih =>
    have hf : ∀ (k : ℕ) (l : List Bool), (if (false :: l).count true = k then (1 : ℝ) else 0) =
        if l.count true = k then 1 else 0 := fun k l ↦ by simp
    cases k with
    | zero =>
      have ht : ∀ l : List Bool, (if (true :: l).count true = 0 then (1 : ℝ) else 0) = 0 :=
        fun l ↦ by simp
      simp only [mean, ht, hf, neg_zero, prob_zero]
      rw [mean_const, ih, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ]
      ring
    | succ k =>
      have ht : ∀ l : List Bool, (if (true :: l).count true = k + 1 then (1 : ℝ) else 0) =
          if l.count true = k then 1 else 0 := fun l ↦ by simp
      simp only [mean, ht, hf, neg_zero, prob_zero]
      rw [ih, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

theorem mean_sq (n : ℕ) : mean 0 n (fun l ↦ (rise l : ℝ) ^ 2) = n := by
  induction n with
  | zero => simp [mean, rise]
  | succ n ih =>
    have e : ∀ l : List Bool, 1 / 2 * (rise (true :: l) : ℝ) ^ 2 +
        1 / 2 * (rise (false :: l) : ℝ) ^ 2 = 1 + (rise l : ℝ) ^ 2 := by
      intro l
      rw [rise_true, rise_false]
      push_cast
      ring
    simp only [mean, neg_zero, prob_zero]
    rw [← mean_const_mul, ← mean_const_mul, ← mean_add]
    simp only [e]
    rw [mean_add 0 n (fun _ ↦ 1), mean_const, ih]
    push_cast
    ring

/-- The middle binomial coefficient, by Chebyshev's inequality. -/
theorem central (n : ℕ) :
    3 / 4 ≤ (2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) + 1) * ((n.choose (n / 2) : ℝ) / 2 ^ n) := by
  obtain ⟨R, hR⟩ : ∃ R, R = Nat.sqrt n + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  rw [← hR, ← hm]
  have hRn : (n : ℝ) ≤ (R : ℝ) ^ 2 := by
    have h : n ≤ R ^ 2 := by
      rw [hR]
      exact (Nat.lt_succ_sqrt' n).le
    exact_mod_cast h
  have hR0 : (0 : ℝ) < R := by
    have h : 0 < R := by omega
    exact_mod_cast h
  have h4 : (0 : ℝ) < 4 * (R : ℝ) ^ 2 := by positivity
  have hpt : ∀ l : List Bool, l.length = n →
      1 + -(1 / (4 * (R : ℝ) ^ 2)) * (rise l : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc (m - R) (m + R), if l.count true = k then (1 : ℝ) else 0 := by
    intro l hl
    have e : -(1 / (4 * (R : ℝ) ^ 2)) * (rise l : ℝ) ^ 2 =
        -((rise l : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2)) := by ring
    rw [Finset.sum_ite_eq, e]
    split_ifs with h
    · have : 0 ≤ (rise l : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2) := by positivity
      linarith
    · have hc := rise_count l
      rw [hl] at hc
      rw [Finset.mem_Icc] at h
      have h' : rise l ≤ -(2 * (R : ℤ)) ∨ 2 * (R : ℤ) ≤ rise l := by omega
      have hi : 4 * (R : ℤ) ^ 2 ≤ rise l ^ 2 := by
        have hR' : (0 : ℤ) ≤ R := Int.natCast_nonneg R
        rcases h' with h' | h' <;> nlinarith
      have hi' : 4 * (R : ℝ) ^ 2 ≤ (rise l : ℝ) ^ 2 := by exact_mod_cast hi
      have : 1 ≤ (rise l : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2) := by
        rw [le_div_iff₀ h4]
        linarith
      linarith
  have h1 : 3 / 4 ≤ mean 0 n fun l ↦ 1 + -(1 / (4 * (R : ℝ) ^ 2)) * (rise l : ℝ) ^ 2 := by
    rw [mean_add 0 n (fun _ ↦ 1), mean_const, mean_const_mul, mean_sq]
    have : (n : ℝ) / (4 * (R : ℝ) ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ h4]
      linarith
    have e : -(1 / (4 * (R : ℝ) ^ 2)) * (n : ℝ) = -((n : ℝ) / (4 * (R : ℝ) ^ 2)) := by ring
    rw [e]
    linarith
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h2 : ∑ k ∈ Finset.Icc (m - R) (m + R), (n.choose k : ℝ) / 2 ^ n ≤
      (Finset.Icc (m - R) (m + R)).card • ((n.choose m : ℝ) / 2 ^ n) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ ?_
    rw [div_le_div_iff_of_pos_right hp, Nat.cast_le, hm]
    exact Nat.choose_le_middle k n
  have h3 : ((Finset.Icc (m - R) (m + R)).card : ℝ) ≤ 2 * (R : ℝ) + 1 := by
    have h : (Finset.Icc (m - R) (m + R)).card ≤ 2 * R + 1 := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast h
  calc (3 : ℝ) / 4 ≤ _ := h1
    _ ≤ _ := mean_mono hpt
    _ = ∑ k ∈ Finset.Icc (m - R) (m + R), (n.choose k : ℝ) / 2 ^ n := by
        rw [mean_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mean_count n k
    _ ≤ _ := h2
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- Binomial coefficients near the middle one, by the quotients of neighbours. -/
theorem choose_ratio {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (1 - 2 * (j : ℝ) ^ 2 / n) * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 + j) : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  rw [← hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction j with
  | zero => simp
  | succ j ih =>
    have hC : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ (n.choose (m + j) : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ (n.choose (m + j + 1) : ℝ) := Nat.cast_nonneg _
    have e : (n.choose (m + j + 1) : ℝ) * ((m : ℝ) + j + 1) =
        (n.choose (m + j) : ℝ) * ((n - (m + j) : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n (m + j))
      rw [Nat.cast_mul, Nat.cast_mul] at h
      rw [← h, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hd : (m : ℝ) - j ≤ ((n - (m + j) : ℕ) : ℝ) := by
      have h : m ≤ (n - (m + j)) + j := by omega
      have h' : (m : ℝ) ≤ (((n - (m + j)) + j : ℕ) : ℝ) := Nat.cast_le.2 h
      rw [Nat.cast_add] at h'
      linarith
    have hn2 : (n : ℝ) ≤ 2 * ((m : ℝ) + j + 1) := by
      have h : n ≤ 2 * (m + j + 1) := by omega
      exact_mod_cast h
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * (2 * (j : ℝ) + 1) / n := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * (j : ℝ) ^ 2 / n := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      positivity
    have hy0 : 0 ≤ y := by
      rw [hy]
      positivity
    rw [← hy] at ih
    have hxD : 2 * (j : ℝ) + 1 ≤ x * ((m : ℝ) + j + 1) := by
      rw [hx, div_mul_eq_mul_div, le_div_iff₀ hn']
      have h := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1)
      linarith
    have h1 : (1 - x) * (n.choose (m + j) : ℝ) ≤ (n.choose (m + j + 1) : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (m : ℝ) + j + 1)
      rw [e]
      have k1 : (1 - x) * ((m : ℝ) + j + 1) ≤ (m : ℝ) - j := by linarith
      have k2 := mul_le_mul_of_nonneg_left k1 ha
      have k3 := mul_le_mul_of_nonneg_left hd ha
      calc _ = (n.choose (m + j) : ℝ) * ((1 - x) * ((m : ℝ) + j + 1)) := by ring
        _ ≤ _ := k2.trans k3
    have e3 : 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / n = x + y := by
      rw [hx, hy]
      push_cast
      ring
    rw [e3]
    change _ ≤ (n.choose (m + j + 1) : ℝ)
    rcases le_or_gt x 1 with hx1 | hx1
    · have k1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hx1)
      have k2 : 0 ≤ x * y * (n.choose m : ℝ) := by positivity
      calc (1 - (x + y)) * (n.choose m : ℝ)
          ≤ (1 - x) * ((1 - y) * (n.choose m : ℝ)) := by linarith
        _ ≤ _ := k1.trans h1
    · have k1 : 0 ≤ (x + y - 1) * (n.choose m : ℝ) := mul_nonneg (by linarith) hC
      linarith

theorem choose_lower {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (h : (|2 * (k : ℝ) - n| + 1) ^ 2 ≤ n) :
    (n.choose (n / 2) : ℝ) / 2 ≤ (n.choose k : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨j, hj, hj'⟩ : ∃ j : ℕ, n.choose k = n.choose (n / 2 + j) ∧
      2 * (j : ℝ) ≤ |2 * (k : ℝ) - n| + 1 := by
    rcases le_total (n / 2) k with hk2 | hk2
    · refine ⟨k - n / 2, by rw [Nat.add_sub_cancel' hk2], ?_⟩
      have h1 : 2 * (k - n / 2) + n ≤ 2 * k + 1 := by omega
      have h2 : 2 * ((k - n / 2 : ℕ) : ℝ) + n ≤ 2 * k + 1 := by exact_mod_cast h1
      have h3 := le_abs_self (2 * (k : ℝ) - n)
      linarith
    · refine ⟨n - k - n / 2, ?_, ?_⟩
      · rw [← Nat.choose_symm hk]
        congr 1
        omega
      · have h1 : 2 * (n - k - n / 2) + 2 * k ≤ n + 1 := by omega
        have h2 : 2 * ((n - k - n / 2 : ℕ) : ℝ) + 2 * k ≤ n + 1 := by exact_mod_cast h1
        have h3 := neg_le_abs (2 * (k : ℝ) - n)
        linarith
  have hj0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
  have h1 : (2 * (j : ℝ)) ^ 2 ≤ n := (pow_le_pow_left₀ hj0 hj' 2).trans h
  have h2 : 2 * (j : ℝ) ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']
    linarith
  have h3 := choose_ratio hn j
  have hC : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * (j : ℝ) ^ 2 / n := ⟨_, rfl⟩
  rw [← hy] at h2 h3
  have h4 := mul_le_mul_of_nonneg_right h2 hC
  rw [hj]
  linarith

theorem point_lower {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (h : (|2 * (k : ℝ) - n| + 1) ^ 2 ≤ n) :
    3 / (40 * √(n : ℝ)) ≤ (n.choose k : ℝ) / 2 ^ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨p, hpp⟩ : ∃ p : ℝ, p = (n.choose (n / 2) : ℝ) / 2 ^ n := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hpp]
    positivity
  have h1 := central n
  rw [← hpp, Nat.cast_add, Nat.cast_one] at h1
  have h2 : (Nat.sqrt n : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
  have h3 : 3 / 4 ≤ 5 * √(n : ℝ) * p :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) hp0)
  have h4 : p / 2 ≤ (n.choose k : ℝ) / 2 ^ n := by
    rw [hpp, div_right_comm, div_le_div_iff_of_pos_right hp]
    exact choose_lower hn hk h
  refine le_trans ?_ h4
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### An interval -/

/-- The fair walk is within `r` of `s` after `n` steps with probability at least a constant times
`r / √n`, if `s` and `r` are at most of the order `√n`. -/
theorem fair_window {n : ℕ} {s r : ℝ} (hr : 2 ≤ r) (h : (|s| + r + 1) ^ 2 ≤ n) :
    r / 2 * (3 / (40 * √(n : ℝ))) ≤ chance 0 n {l | |(rise l : ℝ) - s| ≤ r} := by
  classical
  have hs0 := abs_nonneg s
  have hs1 := le_abs_self s
  have hs2 := neg_abs_le s
  have hsn : |s| + r ≤ n := by nlinarith
  have hn' : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hn'
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = (n + s - r) / 2 := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℝ, hi = (n + s + r) / 2 := ⟨_, rfl⟩
  have hlo0 : 0 ≤ lo := by
    rw [hlo]
    linarith
  have hhi0 : 0 ≤ hi := by
    rw [hhi]
    linarith
  have hW : ∀ k ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨Nat.ceil_le.1 hk.1, (Nat.cast_le.2 hk.2).trans (Nat.floor_le hhi0)⟩
  have hpt : ∀ l : List Bool, l.length = n →
      (∑ k ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, if l.count true = k then (1 : ℝ) else 0) ≤
        if l ∈ {l : List Bool | |(rise l : ℝ) - s| ≤ r} then 1 else 0 := by
    intro l hl
    rw [Finset.sum_ite_eq]
    refine ite_le_ite fun hk ↦ ?_
    obtain ⟨h1, h2⟩ := hW _ hk
    have hc : (rise l : ℝ) = 2 * (l.count true : ℝ) - n := by
      have h := rise_count l
      rw [hl] at h
      exact_mod_cast h
    change |(rise l : ℝ) - s| ≤ r
    rw [hc, abs_le]
    constructor <;> linarith
  have hterm : ∀ k ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
      3 / (40 * √(n : ℝ)) ≤ (n.choose k : ℝ) / 2 ^ n := by
    intro k hk
    obtain ⟨h1, h2⟩ := hW k hk
    have hb : |2 * (k : ℝ) - n| ≤ |s| + r := by
      rw [abs_le]
      constructor <;> linarith
    have hkn : k ≤ n := by
      have : (k : ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine point_lower hn hkn (le_trans ?_ h)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hcard : r / 2 ≤ ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).card : ℝ) := by
    rw [Nat.card_Icc]
    have h1 : ⌊hi⌋₊ + 1 ≤ (⌊hi⌋₊ + 1 - ⌈lo⌉₊) + ⌈lo⌉₊ := by omega
    have h2 : ((⌊hi⌋₊ + 1 : ℕ) : ℝ) ≤ (((⌊hi⌋₊ + 1 - ⌈lo⌉₊) + ⌈lo⌉₊ : ℕ) : ℝ) := Nat.cast_le.2 h1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add] at h2
    have h3 := Nat.lt_floor_add_one hi
    have h4 := Nat.ceil_lt_add_one hlo0
    linarith
  calc r / 2 * (3 / (40 * √(n : ℝ)))
      ≤ ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).card : ℝ) * (3 / (40 * √(n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).card • (3 / (40 * √(n : ℝ))) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ k ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, (n.choose k : ℝ) / 2 ^ n :=
        Finset.card_nsmul_le_sum _ _ _ hterm
    _ = mean 0 n fun l ↦ ∑ k ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
          if l.count true = k then (1 : ℝ) else 0 := by
        rw [mean_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (mean_count n k).symm
    _ ≤ chance 0 n {l | |(rise l : ℝ) - s| ≤ r} := by
        unfold chance
        refine (mean_mono hpt).trans (le_of_eq ?_)
        congr!

/-! ### A small drift -/

theorem mean_tilt (q : ℝ) (n : ℕ) (F : List Bool → ℝ) :
    mean q n F = mean 0 n fun l ↦ Real.exp (q * rise l) / Real.cosh q ^ n * F l := by
  induction n generalizing F with
  | zero => simp [mean, rise]
  | succ n ih =>
    have h1 : ∀ l, Real.exp (q * rise (true :: l)) / Real.cosh q ^ (n + 1) * F (true :: l) =
        Real.exp q / Real.cosh q *
          (Real.exp (q * rise l) / Real.cosh q ^ n * F (true :: l)) := by
      intro l
      have e : q * (rise (true :: l) : ℝ) = q + q * rise l := by
        rw [rise_true]
        push_cast
        ring
      rw [e, Real.exp_add, pow_succ]
      ring
    have h2 : ∀ l, Real.exp (q * rise (false :: l)) / Real.cosh q ^ (n + 1) * F (false :: l) =
        Real.exp (-q) / Real.cosh q *
          (Real.exp (q * rise l) / Real.cosh q ^ n * F (false :: l)) := by
      intro l
      have e : q * (rise (false :: l) : ℝ) = -q + q * rise l := by
        rw [rise_false]
        push_cast
        ring
      rw [e, Real.exp_add, pow_succ]
      ring
    simp only [mean, h1, h2, neg_zero, prob_zero]
    rw [ih fun l ↦ F (true :: l), ih fun l ↦ F (false :: l), mean_const_mul, mean_const_mul, prob,
      prob, Real.cosh_neg]
    ring

/-- A small drift changes probabilities by a factor of at most two, as long as the walk is not far
away. -/
theorem tilt_lower {q B : ℝ} {n : ℕ} {A : Set (List Bool)} (hA : ∀ l ∈ A, |(rise l : ℝ)| ≤ B)
    (h : |q| * B + n * (q ^ 2 / 2) ≤ 1 / 2) : chance 0 n A / 2 ≤ chance q n A := by
  classical
  have e : chance 0 n A / 2 = mean 0 n fun l ↦ 1 / 2 * if l ∈ A then (1 : ℝ) else 0 := by
    rw [mean_const_mul]
    unfold chance
    ring
  rw [e]
  unfold chance
  rw [mean_tilt q]
  refine mean_mono fun l _ ↦ ?_
  by_cases hl : l ∈ A
  · rw [if_pos hl, mul_one, mul_one]
    have hc : 0 < Real.cosh q ^ n := pow_pos (Real.cosh_pos q) n
    have h1 : Real.cosh q ^ n ≤ Real.exp (n * (q ^ 2 / 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.cosh_pos q).le (Real.cosh_le_exp_half_sq q) n
    have h2 : -(|q| * B) ≤ q * rise l := by
      have h3 : |q * (rise l : ℝ)| ≤ |q| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hA l hl) (abs_nonneg q)
      exact (abs_le.1 h3).1
    rw [le_div_iff₀ hc]
    calc 1 / 2 * Real.cosh q ^ n ≤ 1 / 2 * Real.exp (n * (q ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ Real.exp (-(|q| * B) - n * (q ^ 2 / 2)) * Real.exp (n * (q ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have := Real.add_one_le_exp (-(|q| * B) - n * (q ^ 2 / 2))
          linarith
      _ = Real.exp (-(|q| * B)) := by
          rw [← Real.exp_add, sub_add_cancel]
      _ ≤ Real.exp (q * rise l) := Real.exp_le_exp.2 h2
  · rw [if_neg hl, mul_zero, mul_zero]

/-- See `Hits`. -/
theorem hits : Hits := by
  refine ⟨3 / 320, by norm_num, fun Q M hQ hM ↦
    ⟨4 * (M + 1) ^ 2 + 2 * (Q * (M + 1) + Q ^ 2), by positivity, fun K hK η δ hη hηK hδ ↦ ?_⟩⟩
  have hM1 : 0 < M + 1 := by linarith
  have hK4 : 4 * (M + 1) ^ 2 ≤ K := by
    have : 0 ≤ 2 * (Q * (M + 1) + Q ^ 2) := by positivity
    linarith
  have hKQ : 2 * (Q * (M + 1) + Q ^ 2) ≤ K := by
    have : 0 ≤ 4 * (M + 1) ^ 2 := by positivity
    linarith
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK4
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = √K := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact Real.sqrt_pos.2 hK0
  have hwK : w ^ 2 = K := by
    rw [hw]
    exact Real.sq_sqrt hK0.le
  have hMw : 2 * (M + 1) ≤ w := by
    rw [hw, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * (M + 1))]
    refine Real.sqrt_le_sqrt ?_
    linarith
  refine ⟨2 / η + 4 * w, by positivity, fun ρ hρ n hn q hq ↦ ?_⟩
  have h2η : 0 < 2 / η := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hηρ : 2 ≤ η * ρ := by
    have h1 : 2 / η ≤ ρ := by linarith
    rw [div_le_iff₀ hη] at h1
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ρ / w := ⟨_, rfl⟩
  have ht4 : 4 ≤ t := by
    rw [ht, le_div_iff₀ hw0]
    linarith
  have ht2 : 16 ≤ t ^ 2 := by nlinarith
  have hρt : ρ = t * w := by
    rw [ht, div_mul_cancel₀ _ hw0.ne']
  have htK : ρ ^ 2 / K = t ^ 2 := by
    rw [ht, div_pow, hwK]
  rw [htK, abs_le] at hn
  obtain ⟨hn1, hn2⟩ := hn
  -- the window is short compared with `√n`
  have hδη : |δ| + η ≤ (M + 1) / K := by
    rw [add_div]
    exact add_le_add hδ hηK
  have hwin : (|δ| + η) * ρ ≤ t / 2 := by
    have h1 : (M + 1) / K * ρ ≤ t / 2 := by
      rw [← hwK, hρt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hMw (by positivity : 0 ≤ t * w / 2)
      nlinarith
    exact (mul_le_mul_of_nonneg_right hδη hρ0.le).trans h1
  have hsize : (|δ * ρ| + η * ρ + 1) ^ 2 ≤ n := by
    have e : |δ * ρ| + η * ρ + 1 = (|δ| + η) * ρ + 1 := by
      rw [abs_mul, abs_of_pos hρ0]
      ring
    have h0 : 0 ≤ (|δ| + η) * ρ + 1 := by positivity
    rw [e]
    calc ((|δ| + η) * ρ + 1) ^ 2 ≤ (t / 2 + 1) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      _ ≤ n := by nlinarith [mul_nonneg (sub_nonneg.2 ht4) (by linarith : 0 ≤ t)]
  have hset : {l : List Bool | |(rise l : ℝ) / ρ - δ| ≤ η} =
      {l : List Bool | |(rise l : ℝ) - δ * ρ| ≤ η * ρ} := by
    ext l
    have e : (rise l : ℝ) / ρ - δ = ((rise l : ℝ) - δ * ρ) / ρ := by
      rw [sub_div, mul_div_cancel_right₀ _ hρ0.ne']
    change |(rise l : ℝ) / ρ - δ| ≤ η ↔ |(rise l : ℝ) - δ * ρ| ≤ η * ρ
    rw [e, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
  -- the drift is small
  have hA : ∀ l ∈ {l : List Bool | |(rise l : ℝ) - δ * ρ| ≤ η * ρ},
      |(rise l : ℝ)| ≤ (|δ| + η) * ρ := by
    intro l hl
    have hl' : |(rise l : ℝ) - δ * ρ| ≤ η * ρ := hl
    calc |(rise l : ℝ)| = |((rise l : ℝ) - δ * ρ) + δ * ρ| := by rw [sub_add_cancel]
      _ ≤ |(rise l : ℝ) - δ * ρ| + |δ * ρ| := abs_add_le _ _
      _ ≤ η * ρ + |δ| * ρ := by
          rw [abs_mul δ ρ, abs_of_pos hρ0]
          linarith
      _ = (|δ| + η) * ρ := by ring
  have hdrift : |q / ρ| * ((|δ| + η) * ρ) + n * ((q / ρ) ^ 2 / 2) ≤ 1 / 2 := by
    have h1 : |q / ρ| * ((|δ| + η) * ρ) = |q| * (|δ| + η) := by
      rw [abs_div, abs_of_pos hρ0]
      field_simp
    have h2 : |q| * (|δ| + η) ≤ Q * ((M + 1) / K) :=
      mul_le_mul hq hδη (by positivity) hQ
    have h3 : (n : ℝ) ≤ 2 * t ^ 2 := by linarith
    have hq2 : q ^ 2 ≤ Q ^ 2 := by
      rw [← sq_abs q]
      exact pow_le_pow_left₀ (abs_nonneg q) hq 2
    have h4 : (n : ℝ) * ((q / ρ) ^ 2 / 2) ≤ Q ^ 2 / K := by
      calc (n : ℝ) * ((q / ρ) ^ 2 / 2) ≤ 2 * t ^ 2 * ((q / ρ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = q ^ 2 / K := by
            rw [← htK]
            field_simp
        _ ≤ Q ^ 2 / K := by
            rw [div_le_div_iff_of_pos_right hK0]
            exact hq2
    have h5 : Q * ((M + 1) / K) + Q ^ 2 / K ≤ 1 / 2 := by
      have e : Q * ((M + 1) / K) + Q ^ 2 / K = (Q * (M + 1) + Q ^ 2) / K := by ring
      rw [e, div_le_iff₀ hK0]
      linarith
    rw [h1]
    linarith
  -- put together
  rw [hset]
  refine le_trans ?_ (tilt_lower hA hdrift)
  have hf := fair_window hηρ hsize
  have hsq : √(n : ℝ) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 : 0 < √(n : ℝ) := by
    refine Real.sqrt_pos.2 ?_
    linarith
  have hlast : 3 / 320 * η * √K ≤ η * ρ / 2 * (3 / (40 * √(n : ℝ))) / 2 := by
    have e : η * ρ / 2 * (3 / (40 * √(n : ℝ))) / 2 = 3 * (η * ρ) / (160 * √(n : ℝ)) := by
      ring
    rw [e, le_div_iff₀ (by positivity), ← hw, hρt]
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ η * w)
    linarith
  linarith

end FiniteRangeExclusion.Growth.Walk
