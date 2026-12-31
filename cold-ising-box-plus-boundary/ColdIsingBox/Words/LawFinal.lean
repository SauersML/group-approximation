/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.LawGap

/-!
# The numbers of defects under the true law

Part (b) of Lemma 5 of the paper on surfaces, `Kinds.variance_law_le`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] {K : Kinds A} (h : K.Good)
include h

theorem exact_nonneg (n : A → Fin (K.T + 1)) : 0 ≤ K.exact n := by
  unfold exact
  split_ifs
  swap
  · exact le_rfl
  refine mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun a _ ↦
    div_nonneg (pow_nonneg (h.p_pos a).le _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    (pow_nonneg (P_pos h).le _)

theorem exact_none0 :
    K.exact K.none0 = (K.T.choose ((K.T + K.Y) / 2).toNat : ℝ) * K.P ^ K.T := by
  have hY := abs_le.1 h.Y_le
  have hT := h.T_large
  have hl := h.l₁_le
  have e1 : K.k₁ (K.none0) = 0 := by simp [k₁, none0]
  have e2 : K.k₂ (K.none0) = 0 := by simp [k₂, none0]
  have e3 : K.k₃ (K.none0) = 0 := by simp [k₃, none0]
  unfold exact
  rw [e1, e2, e3]
  rw [if_pos (by omega)]
  have e4 : ∏ a, K.p a ^ (K.none0 a : ℕ) / ((K.none0 a : ℕ).factorial : ℝ) = 1 :=
    prod_eq_one fun a _ ↦ by simp [none0]
  have f : (((K.T : ℤ) - 2 * K.l₁ - 0).toNat.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [e4, add_zero, div_self f]
  simp

theorem choose_middle_ge : (2 : ℝ) ^ K.T / (K.T + 1) * Real.exp (-(K.T / 1000) - 1) ≤
    (K.T.choose ((K.T + K.Y) / 2).toNat : ℝ) := by
  have hY := abs_le.1 h.Y_le
  have hT := h.T_large
  have hl := h.l₁_le
  have key : ∀ d, K.T / 2 + d ≤ K.T * 2 / 3 →
      K.T.choose (K.T / 2) ≤ 2 ^ d * K.T.choose (K.T / 2 + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have e := Nat.choose_succ_right_eq K.T (K.T / 2 + d)
      refine Nat.le_of_mul_le_mul_right (c := K.T / 2 + d + 1) ?_ (by omega)
      rw [mul_assoc 2, show K.T / 2 + (d + 1) = K.T / 2 + d + 1 from rfl, e, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  set u := ((K.T + K.Y) / 2).toNat with hu
  obtain ⟨i, hi⟩ := h.even_TY
  have uT : u ≤ K.T := by omega
  obtain ⟨d, hd, e⟩ : ∃ d, 800 * d ≤ K.T + 800 ∧ K.T.choose u = K.T.choose (K.T / 2 + d) := by
    rcases le_total (K.T / 2) u with c | c
    · exact ⟨u - K.T / 2, by omega, by rw [show K.T / 2 + (u - K.T / 2) = u by omega]⟩
    · refine ⟨K.T - u - K.T / 2, by omega, ?_⟩
      rw [show K.T / 2 + (K.T - u - K.T / 2) = K.T - u by omega, Nat.choose_symm uT]
  have h1 : 2 ^ K.T ≤ (K.T + 1) * K.T.choose (K.T / 2) := by
    rw [← Nat.sum_range_choose K.T]
    refine (sum_le_sum fun i _ ↦ Nat.choose_le_middle i K.T).trans (le_of_eq ?_)
    rw [sum_const, card_range, smul_eq_mul]
  have h2 : 2 ^ K.T ≤ (K.T + 1) * (2 ^ d * K.T.choose u) := by
    rw [e]
    exact h1.trans (Nat.mul_le_mul_left _ (key d (by omega)))
  have h3 : (2 : ℝ) ^ d * Real.exp (-(K.T / 1000) - 1) ≤ 1 := by
    have e2 : (2 : ℝ) ^ d = Real.exp (d * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [e2, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have l2 := Real.log_two_lt_d9
    have d' : 800 * (d : ℝ) ≤ K.T + 800 := by exact_mod_cast hd
    have T' : (1000 : ℝ) ≤ K.T := by exact_mod_cast hT
    have := mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (α := ℝ) d)
    linarith
  have h4 : (2 : ℝ) ^ K.T / (K.T + 1) ≤ 2 ^ d * (K.T.choose u : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm (2 ^ d * _)]
    exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) h3

theorem exact_none0_ge : Real.exp (-(K.T / 250)) / (K.T + 1) ≤ K.exact K.none0 := by
  have hP : Real.exp (-(2 / 1000)) ≤ 2 * K.P := by
    have h1 : (999 : ℝ) / 1000 ≤ 2 * K.P := by
      have := sum_p_le h
      unfold P
      linarith
    refine le_trans ?_ h1
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    norm_num
  have h2 : Real.exp (-(2 * K.T / 1000)) ≤ (2 * K.P) ^ K.T := by
    have := pow_le_pow_left₀ (Real.exp_pos _).le hP K.T
    refine le_trans (le_of_eq ?_) this
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : Real.exp (-(K.T / 250)) ≤
      Real.exp (-(2 * K.T / 1000)) * Real.exp (-(K.T / 1000) - 1) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have T' : (1000 : ℝ) ≤ K.T := by exact_mod_cast h.T_large
    linarith
  rw [exact_none0 h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choose_middle_ge h)
    (pow_nonneg (P_pos h).le _))
  have e : (2 : ℝ) ^ K.T / (K.T + 1) * Real.exp (-(K.T / 1000) - 1) * K.P ^ K.T =
      (2 * K.P) ^ K.T * Real.exp (-(K.T / 1000) - 1) / (K.T + 1) := by
    rw [mul_pow]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right
    (h3.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)) (by positivity)

theorem exact_none0_pos : 0 < K.exact K.none0 :=
  lt_of_lt_of_le (div_pos (Real.exp_pos _) (by positivity)) (exact_none0_ge h)

omit h in
theorem descFact_le (a b k : ℕ) (hab : a ≤ b) :
    ((a + k).factorial : ℝ) / a.factorial ≤ ((b + k).factorial : ℝ) / b.factorial := by
  have e : ∀ m : ℕ, ((m + k).factorial : ℝ) / m.factorial = ((m + 1).ascFactorial k : ℝ) := by
    intro m
    rw [← Nat.factorial_mul_ascFactorial m k, Nat.cast_mul, mul_div_cancel_left₀]
    exact_mod_cast m.factorial_ne_zero
  have mono : ∀ j, (a + 1).ascFactorial j ≤ (b + 1).ascFactorial j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  rw [e, e]
  exact_mod_cast mono k

/-- The terms of the multinomial theorem for the numbers of signs and of defects. -/
noncomputable def term (K : Kinds A) (x : ℝ) (y : A → ℝ) (n : A → Fin (K.T + 1)) : ℝ :=
  (((K.T - K.k₂ n).toNat + (K.k₁ n).toNat).factorial : ℝ) / (K.T - K.k₂ n).toNat.factorial *
    x ^ (K.T - K.k₂ n).toNat * ∏ a, y a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ)

omit h [DecidableEq A] in
theorem k₁_toNat (n : A → Fin (K.T + 1)) : (K.k₁ n).toNat = ∑ a, (n a : ℕ) := by
  unfold k₁
  rw [← Nat.cast_sum, Int.toNat_natCast]

/-- The words of duration at most `T` have total weight at most `∑ m ≤ T, (x + ∑ y)^m`. -/
theorem sum_term_le (x : ℝ) (hx : 0 ≤ x) (y : A → ℝ) (hy : ∀ a, 0 ≤ y a)
    (S : Finset (A → Fin (K.T + 1))) (hS : ∀ n ∈ S, K.k₂ n ≤ K.T) :
    ∑ n ∈ S, K.term x y n ≤ ∑ m ∈ range (K.T + 1), (x + ∑ a, y a) ^ m := by
  set len : (A → Fin (K.T + 1)) → ℕ := fun n ↦ (K.T - K.k₂ n).toNat + ∑ a, (n a : ℕ) with hlen
  have hlt : ∀ n ∈ S, len n ∈ range (K.T + 1) := by
    intro n hn
    have h1 := hS n hn
    have h2 : ((∑ a, (n a : ℕ) : ℕ) : ℤ) ≤ K.k₂ n := by
      unfold k₂
      push_cast
      refine sum_le_sum fun a _ ↦ ?_
      have : (1 : ℤ) ≤ K.t a := by exact_mod_cast h.t_pos a
      nlinarith [Int.natCast_nonneg (n a : ℕ)]
    rw [mem_range, hlen]
    dsimp only
    omega
  rw [← sum_fiberwise_of_maps_to hlt]
  refine sum_le_sum fun m _ ↦ ?_
  set f : Option A → ℝ := fun o ↦ o.elim x y with hf
  set c : (A → Fin (K.T + 1)) → Option A → ℕ :=
    fun n o ↦ o.elim (K.T - K.k₂ n).toNat fun a ↦ (n a : ℕ) with hc
  have hsum : ∑ o, f o = x + ∑ a, y a := by rw [Fintype.sum_option]; rfl
  rw [← hsum, sum_pow_eq_sum_piAntidiag univ f m]
  have hterm : ∀ n ∈ S.filter (fun n ↦ len n = m),
      K.term x y n = (Nat.multinomial univ (c n) : ℝ) * ∏ o, f o ^ c n o := by
    intro n _
    have hs : ∑ o, c n o = (K.T - K.k₂ n).toNat + ∑ a, (n a : ℕ) := by
      rw [Fintype.sum_option]; rfl
    have hm := Nat.multinomial_spec univ (c n)
    rw [hs, Fintype.prod_option] at hm
    have hm' : (((K.T - K.k₂ n).toNat.factorial : ℝ) * ∏ a, ((n a : ℕ).factorial : ℝ)) *
        (Nat.multinomial univ (c n) : ℝ) =
        (((K.T - K.k₂ n).toNat + ∑ a, (n a : ℕ)).factorial : ℝ) := by exact_mod_cast hm
    have f1 : (((K.T - K.k₂ n).toNat.factorial : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ∏ a, ((n a : ℕ).factorial : ℝ) ≠ 0 :=
      prod_ne_zero_iff.2 fun a _ ↦ by exact_mod_cast Nat.factorial_ne_zero _
    unfold term
    rw [k₁_toNat, ← hm', Fintype.prod_option, prod_div_distrib]
    change _ = _ * (x ^ (K.T - K.k₂ n).toNat * ∏ a, y a ^ (n a : ℕ))
    field_simp
  rw [sum_congr rfl hterm]
  have inj : Set.InjOn c ↑(S.filter fun n ↦ len n = m) := by
    intro n _ n' _ e
    funext a
    exact Fin.ext (congrFun e (some a))
  rw [← sum_image (f := fun k ↦ (Nat.multinomial univ k : ℝ) * ∏ o, f o ^ k o) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun o _ ↦ pow_nonneg (by
      cases o
      · exact hx
      · exact hy _) _)
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
  rw [mem_piAntidiag]
  refine ⟨?_, fun o _ ↦ mem_univ _⟩
  rw [Fintype.sum_option]
  exact (mem_filter.1 hn).2

theorem exact_le_term (n : A → Fin (K.T + 1)) (hn : K.k₂ n ≤ K.T) :
    K.exact n * Real.exp (2 * K.size n) ≤
      K.term (2 * K.P) (fun a ↦ K.p a * Real.exp (2 * K.w a)) n := by
  have hPpos := P_pos h
  have prod0 : 0 ≤ ∏ a, K.p a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) :=
    prod_nonneg fun a _ ↦ div_nonneg (pow_nonneg (h.p_pos a).le _) (Nat.cast_nonneg _)
  have eprod : ∏ a, (K.p a * Real.exp (2 * K.w a)) ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) =
      (∏ a, K.p a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ)) * Real.exp (2 * K.size n) := by
    rw [exp_mul_size, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ ↦ ?_
    rw [mul_pow]
    ring
  unfold term
  rw [eprod, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  unfold exact
  split_ifs with hc
  swap
  · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (by linarith) _)) prod0
  have k0 : 0 ≤ K.k₁ n := sum_nonneg fun a _ ↦ Int.natCast_nonneg _
  have e1 : (K.T - 2 * K.l₁ - K.k₂ n + K.k₁ n).toNat =
      (K.T - 2 * K.l₁ - K.k₂ n).toNat + (K.k₁ n).toNat := by omega
  have hab : (K.T - 2 * K.l₁ - K.k₂ n).toNat ≤ (K.T - K.k₂ n).toNat := by omega
  have d := descFact_le _ _ (K.k₁ n).toNat hab
  rw [e1]
  have ch : (((K.T - K.k₂ n).toNat.choose ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat : ℕ) : ℝ) ≤
      2 ^ (K.T - K.k₂ n).toNat := by exact_mod_cast Nat.choose_le_two_pow _ _
  rw [mul_pow]
  set D := (((K.T - 2 * K.l₁ - K.k₂ n).toNat + (K.k₁ n).toNat).factorial : ℝ) /
    (K.T - 2 * K.l₁ - K.k₂ n).toNat.factorial
  set E := (((K.T - K.k₂ n).toNat + (K.k₁ n).toNat).factorial : ℝ) /
    (K.T - K.k₂ n).toNat.factorial
  set Q := ∏ a, K.p a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ)
  have D0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have E0 : 0 ≤ E := D0.trans d
  calc Q * D * ((K.T - K.k₂ n).toNat.choose ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat) *
        K.P ^ (K.T - K.k₂ n).toNat
      ≤ Q * E * 2 ^ (K.T - K.k₂ n).toNat * K.P ^ (K.T - K.k₂ n).toNat := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hPpos.le _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left d prod0) ch (Nat.cast_nonneg _)
          (mul_nonneg prod0 E0)
    _ = E * (2 ^ (K.T - K.k₂ n).toNat * K.P ^ (K.T - K.k₂ n).toNat) * Q := by ring

/-- The true weight of the untypical numbers. -/
theorem sum_exact_untypical :
    ∑ n ∈ K.typicalᶜ, K.exact n ≤
      K.exact K.none0 * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000)) := by
  have hPpos := P_pos h
  set S := K.typicalᶜ.filter fun n ↦ K.k₂ n ≤ K.T with hS
  have e0 : ∑ n ∈ K.typicalᶜ, K.exact n = ∑ n ∈ S, K.exact n := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    split_ifs with hc
    · rfl
    · unfold exact
      rw [if_neg]
      intro c
      omega
  set y : A → ℝ := fun a ↦ K.p a * Real.exp (2 * K.w a) with hy
  have y0 : ∀ a, 0 ≤ y a := fun a ↦ mul_nonneg (h.p_pos a).le (Real.exp_pos _).le
  have key : ∀ n ∈ S, K.exact n ≤ Real.exp (-(2 * K.M)) * K.term (2 * K.P) y n := by
    intro n hn
    rw [hS, mem_filter] at hn
    have hM : (K.M : ℝ) ≤ K.size n := by
      have : ¬K.size n ≤ K.M := by simpa [typical] using hn.1
      exact_mod_cast (show K.M ≤ K.size n by omega)
    have h1 : 1 ≤ Real.exp (-(2 * K.M)) * Real.exp (2 * K.size n) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    refine (le_mul_of_one_le_right (exact_nonneg h n) h1).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exact_le_term h n hn.2) (Real.exp_pos _).le
  have base : 2 * K.P + ∑ a, y a ≤ 1 + 1 / 1000 := by
    have h1 : ∑ a, y a ≤ 1 / 1000 := by
      refine le_trans (sum_le_sum fun a _ ↦ ?_) h.small
      have w0 : (0 : ℝ) ≤ K.w a := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (h.p_pos a).le
    have h2 : 2 * K.P ≤ 1 := by linarith [(P_bounds h).2]
    linarith
  have base0 : 0 ≤ 2 * K.P + ∑ a, y a := add_nonneg (by linarith) (sum_nonneg fun a _ ↦ y0 a)
  have tot : ∑ n ∈ S, K.term (2 * K.P) y n ≤ (K.T + 1) * Real.exp (K.T / 1000) := by
    refine (sum_term_le h _ (by linarith) y y0 S fun n hn ↦ (mem_filter.1 hn).2).trans ?_
    have : ∀ m ∈ range (K.T + 1), (2 * K.P + ∑ a, y a) ^ m ≤ Real.exp (K.T / 1000) := by
      intro m hm
      rw [mem_range] at hm
      have h1 : 2 * K.P + ∑ a, y a ≤ Real.exp (1 / 1000) :=
        base.trans (by linarith [Real.add_one_le_exp (1 / 1000 : ℝ)])
      refine (pow_le_pow_left₀ base0 h1 m).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (m : ℝ) ≤ K.T := by exact_mod_cast (show m ≤ K.T by omega)
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have low := exact_none0_ge h
  have Tpos : (0 : ℝ) < K.T + 1 := by positivity
  rw [e0]
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left tot (Real.exp_pos _).le).trans ?_
  have fin : Real.exp (-(2 * K.M)) * ((K.T + 1) * Real.exp (K.T / 1000)) ≤
      Real.exp (-(K.T / 250)) / (K.T + 1) * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000)) := by
    have e : Real.exp (-(K.T / 250)) / (K.T + 1) * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000))
        = (K.T + 1) * (Real.exp (-(K.T / 250)) * Real.exp (2 - 5 * K.T / 1000)) := by
      field_simp
    rw [e, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tpos.le
    have := M_bound h
    linarith
  exact fin.trans (mul_le_mul_of_nonneg_right low (by positivity))

theorem sum_exact_pos : 0 < ∑ n, K.exact n :=
  lt_of_lt_of_le (exact_none0_pos h)
    (single_le_sum (fun n _ ↦ exact_nonneg h n) (mem_univ _))

theorem law_nonneg (n : A → Fin (K.T + 1)) : 0 ≤ K.law n :=
  div_nonneg (exact_nonneg h n) (sum_exact_pos h).le

theorem law_isProbability : IsProbability K.law where
  nonneg := law_nonneg h
  sum_eq_one := by
    unfold law
    rw [← sum_div, div_self (sum_exact_pos h).ne']

/-- Detailed balance of the true law on the typical set. -/
theorem law_balance {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T)
    (hn : n ∈ K.typical) (hu : up n a ∈ K.typical) :
    K.law n * K.birth a n = K.law (up n a) * ((n a : ℕ) + 1) := by
  have b := clipped_balance h ha
  unfold law
  rw [exact_eq h hn, exact_eq h hu]
  linear_combination (K.P ^ K.T / ((K.T / 4).factorial : ℝ) / ∑ m, K.exact m) * b

omit h in
theorem lt_of_mem_typical (h : K.Good) {n : A → Fin (K.T + 1)} (hn : n ∈ K.typical) (a : A) :
    (n a : ℕ) < K.T := by
  have hs : K.size n ≤ K.M := by simpa [typical] using hn
  have h1 : (n a : ℕ) * K.w a ≤ K.size n :=
    single_le_sum (f := fun c ↦ (n c : ℕ) * K.w c) (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  have h2 : (n a : ℕ) ≤ (n a : ℕ) * K.w a := Nat.le_mul_of_pos_right _ (h.w_pos a)
  have h3 : 200 * K.M ≤ K.T := Nat.mul_div_le _ _
  have := h.T_large
  omega

/-- **The numbers of defects.** -/
theorem variance_law_le (h1 : Real.exp (1 - K.T / 250) ≤ 1 / 2)
    (h2 : (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) ≤ 1 / 2)
    (F : (A → Fin (K.T + 1)) → ℝ) (lo hi : ℝ) (hF : ∀ n, lo ≤ F n ∧ F n ≤ hi) :
    variance K.law F ≤
      8 * (∑ n ∈ K.typical, ∑ a with up n a ∈ K.typical,
          K.law n * K.birth a n * (F (up n a) - F n) ^ 2)
        + (4 * Real.exp (1 - K.T / 250) + (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000))
          * (hi - lo) ^ 2 := by
  classical
  set G := K.typical with hG
  have h0 : K.none0 ∈ G := by
    rw [hG, typical, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp [size, none0]
  set Z := ∑ n, K.clipped n with hZ
  have Zge : K.clipped K.none0 ≤ Z :=
    single_le_sum (fun n _ ↦ (clipped_pos h n).le) (mem_univ _)
  have Zpos : 0 < Z := lt_of_lt_of_le (clipped_pos h _) Zge
  set ν : (A → Fin (K.T + 1)) → ℝ := fun n ↦ K.clipped n / Z with hν
  have νpos : ∀ n, 0 < ν n := fun n ↦ div_pos (clipped_pos h n) Zpos
  have νprob : IsProbability ν := ⟨fun n ↦ (νpos n).le, by rw [← sum_div, div_self Zpos.ne']⟩
  set O := hi - lo with hO
  have O2 : ∀ x y : A → Fin (K.T + 1), ∀ c, lo ≤ c → c ≤ hi → (F x - c) ^ 2 ≤ O ^ 2 := by
    intro x _ c c1 c2
    refine sq_le_sq' ?_ ?_ <;> linarith [(hF x).1, (hF x).2]
  set Fh : (A → Fin (K.T + 1)) → ℝ := fun n ↦ if n ∈ G then F n else F K.none0 with hFh
  have Fhb : ∀ n, lo ≤ Fh n ∧ Fh n ≤ hi := by
    intro n
    rw [hFh]
    dsimp only
    split_ifs
    · exact hF n
    · exact hF _
  set m := mean ν Fh with hm
  have mb : lo ≤ m ∧ m ≤ hi := by
    rw [hm]
    unfold mean
    have e : ∀ c : ℝ, ∑ n, ν n * c = c := fun c ↦ by rw [← sum_mul, νprob.sum_eq_one, one_mul]
    constructor
    · refine (e lo).symm.le.trans (sum_le_sum fun n _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (Fhb n).1 (νpos n).le
    · refine (sum_le_sum fun n _ ↦ ?_).trans (e hi).le
      exact mul_le_mul_of_nonneg_left (Fhb n).2 (νpos n).le
  -- the two laws on the typical set
  set μG := ∑ n ∈ G, K.law n with hμG
  set νG := ∑ n ∈ G, ν n with hνG
  have lprob := law_isProbability h
  have μc : ∑ n ∈ Gᶜ, K.law n ≤ (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) := by
    have t := sum_exact_untypical h
    have le0 : K.exact K.none0 ≤ ∑ n, K.exact n :=
      single_le_sum (fun n _ ↦ exact_nonneg h n) (mem_univ _)
    unfold law
    rw [← sum_div, div_le_iff₀ (sum_exact_pos h), mul_comm]
    exact t.trans (mul_le_mul_of_nonneg_right le0 (by positivity))
  have νc : ∑ n ∈ Gᶜ, ν n * K.size n ≤ Real.exp (1 - K.T / 250) := by
    have t := sum_clipped_untypical h
    have e : ∑ n ∈ Gᶜ, ν n * K.size n = (∑ n ∈ Gᶜ, K.clipped n * K.size n) / Z := by
      rw [sum_div]
      exact sum_congr rfl fun n _ ↦ by rw [hν]; ring
    rw [e, div_le_iff₀ Zpos, mul_comm (Real.exp _)]
    exact t.trans (mul_le_mul_of_nonneg_right Zge (Real.exp_pos _).le)
  have size1 : ∀ n ∈ Gᶜ, (1 : ℝ) ≤ K.size n := by
    intro n hn
    have : ¬K.size n ≤ K.M := by simpa [hG, typical] using hn
    exact_mod_cast (show 1 ≤ K.size n by omega)
  have νc1 : ∑ n ∈ Gᶜ, ν n ≤ 1 / 2 :=
    (sum_le_sum fun n hn ↦ le_mul_of_one_le_right (νpos n).le (size1 n hn)).trans (νc.trans h1)
  have μG2 : 1 / 2 ≤ μG := by
    have := sum_add_sum_compl G K.law
    rw [lprob.sum_eq_one] at this
    linarith
  have νG2 : 1 / 2 ≤ νG := by
    have := sum_add_sum_compl G ν
    rw [νprob.sum_eq_one] at this
    linarith
  have μG1 : μG ≤ 1 :=
    lprob.sum_eq_one ▸ sum_le_univ_sum_of_nonneg lprob.nonneg
  have νG1 : νG ≤ 1 :=
    νprob.sum_eq_one ▸ sum_le_univ_sum_of_nonneg νprob.nonneg
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = μG / νG := ⟨_, rfl⟩
  have νGpos : 0 < νG := by linarith
  have κpos : 0 < κ := hκ ▸ div_pos (by linarith) νGpos
  have κ2 : κ ≤ 2 := by
    rw [hκ, div_le_iff₀ νGpos]
    linarith
  have prop : ∀ n ∈ G, K.law n = κ * ν n := by
    intro n hn
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n ∈ G, K.law n = c * ν n := by
      refine ⟨K.P ^ K.T / ((K.T / 4).factorial : ℝ) * Z / ∑ x, K.exact x, fun x hx ↦ ?_⟩
      unfold law
      rw [exact_eq h hx, hν]
      have := Zpos.ne'
      have := (sum_exact_pos h).ne'
      field_simp
    have : μG = c * νG := by rw [hμG, hνG, mul_sum]; exact sum_congr rfl hc
    rw [hc n hn, hκ, this, mul_div_cancel_right₀ _ νGpos.ne']
  -- the gap of the clipped chain
  have gap := variance_le_of_defects νprob νpos (r := K.birth) (birth_nonneg h)
    (fun a n ha ↦ by
      rw [hν]
      dsimp only
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, clipped_balance h ha])
    (w := fun a ↦ (K.w a : ℝ)) (fun a ↦ by exact_mod_cast h.w_pos a)
    (fun n b hb ↦ sum_birth_sub_le h n b hb) Fh
  -- births and deaths give the same energy
  set Bs : ℝ := ∑ n, ∑ a, if (n a : ℕ) < K.T then
    ν n * K.birth a n * (Fh n - Fh (up n a)) ^ 2 else 0 with hBs
  have en : energy ν (birthDeath K.birth) Fh = Bs := by
    unfold birthDeath
    rw [energy_ofMoves]
    have e1 : ∀ n, ∑ i, ν n * rate K.birth n i * (Fh n - Fh (move n i)) ^ 2 =
        (∑ a, if (n a : ℕ) < K.T then
          ν n * K.birth a n * (Fh n - Fh (up n a)) ^ 2 else 0) +
        ∑ a, ν n * ((n a : ℕ) : ℝ) * (Fh n - Fh (down n a)) ^ 2 := by
      intro n
      rw [Fintype.sum_sum_type]
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      change ν n * (if (n a : ℕ) < K.T then K.birth a n else 0) * (Fh n - Fh (up n a)) ^ 2 = _
      split_ifs
      · rfl
      · rw [mul_zero, zero_mul]
    have deaths : ∑ n, ∑ a, ν n * ((n a : ℕ) : ℝ) * (Fh n - Fh (down n a)) ^ 2 = Bs := by
      rw [hBs, sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_filter]
      symm
      have hne : ∑ n, ν n * ((n a : ℕ) : ℝ) * (Fh n - Fh (down n a)) ^ 2 =
          ∑ n with 0 < (n a : ℕ), ν n * ((n a : ℕ) : ℝ) * (Fh n - Fh (down n a)) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        split_ifs with hc
        · rfl
        · have : (n a : ℕ) = 0 := by omega
          rw [this, Nat.cast_zero, mul_zero, zero_mul]
      rw [hne]
      refine sum_bij' (fun n _ ↦ up n a) (fun n _ ↦ down n a) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_filter] at hn ⊢
        exact ⟨mem_univ _, by rw [up_same hn.2]; omega⟩
      · intro n hn
        rw [mem_filter] at hn ⊢
        have := (n a).isLt
        exact ⟨mem_univ _, by rw [down_same]; omega⟩
      · intro n hn
        exact down_up (mem_filter.1 hn).2
      · intro n hn
        exact up_down (mem_filter.1 hn).2
      · intro n hn
        have ha := (mem_filter.1 hn).2
        have b : ν n * K.birth a n = ν (up n a) * ((n a : ℕ) + 1) := by
          rw [hν]
          dsimp only
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, clipped_balance h ha]
        rw [down_up ha, up_same ha, b]
        push_cast
        ring
    rw [sum_congr rfl fun n _ ↦ e1 n, sum_add_distrib, deaths, ← hBs]
    ring
  set good : ℝ := ∑ n ∈ G, ∑ a with up n a ∈ G,
    K.law n * K.birth a n * (F (up n a) - F n) ^ 2 with hgood
  have good0 : 0 ≤ good := sum_nonneg fun n _ ↦ sum_nonneg fun a _ ↦
    mul_nonneg (mul_nonneg (law_nonneg h n) (birth_nonneg h a n)) (sq_nonneg _)
  have Bsle : Bs ≤ good / κ + Real.exp (1 - K.T / 250) * O ^ 2 := by
    set P₁ : (A → Fin (K.T + 1)) → A → ℝ := fun n a ↦ if up n a ∈ G then
      K.law n * K.birth a n * (F (up n a) - F n) ^ 2 / κ else 0 with hP₁
    set P₂ : (A → Fin (K.T + 1)) → A → ℝ := fun n a ↦ if (n a : ℕ) < K.T ∧ up n a ∈ Gᶜ then
      ν (up n a) * ((n a : ℕ) + 1) * O ^ 2 else 0 with hP₂
    have p1 : ∀ n a, 0 ≤ P₁ n a := by
      intro n a
      rw [hP₁]
      dsimp only
      split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (law_nonneg h n) (birth_nonneg h a n))
          (sq_nonneg _)) κpos.le
      · exact le_rfl
    have p2 : ∀ n a, 0 ≤ P₂ n a := by
      intro n a
      rw [hP₂]
      dsimp only
      split_ifs
      · exact mul_nonneg (mul_nonneg (νpos _).le (by positivity)) (sq_nonneg _)
      · exact le_rfl
    have split : ∀ n a, (if (n a : ℕ) < K.T then
          ν n * K.birth a n * (Fh n - Fh (up n a)) ^ 2 else 0) ≤
        (if n ∈ G then P₁ n a else 0) + P₂ n a := by
      intro n a
      have r0 : 0 ≤ (if n ∈ G then P₁ n a else 0) := by
        split_ifs
        · exact p1 n a
        · exact le_rfl
      by_cases ha : (n a : ℕ) < K.T
      swap
      · rw [if_neg ha]
        exact add_nonneg r0 (p2 n a)
      rw [if_pos ha]
      by_cases hn : n ∈ G
      · by_cases hu : up n a ∈ G
        · have e : ν n * K.birth a n * (Fh n - Fh (up n a)) ^ 2 = P₁ n a := by
            have f1 : Fh n = F n := if_pos hn
            have f2 : Fh (up n a) = F (up n a) := if_pos hu
            rw [hP₁]
            dsimp only
            rw [if_pos hu, f1, f2, prop n hn]
            field_simp
            ring
          rw [e, if_pos hn]
          linarith [p2 n a]
        · have e : P₂ n a = ν (up n a) * ((n a : ℕ) + 1) * O ^ 2 := by
            rw [hP₂]
            exact if_pos ⟨ha, mem_compl.2 hu⟩
          have b : ν n * K.birth a n = ν (up n a) * ((n a : ℕ) + 1) := by
            rw [hν]
            dsimp only
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, clipped_balance h ha]
          have le : ν n * K.birth a n * (Fh n - Fh (up n a)) ^ 2 ≤ P₂ n a := by
            rw [e, ← b]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (νpos n).le (birth_nonneg h a n))
            have f1 : Fh n = F n := if_pos hn
            rw [f1]
            exact O2 n n _ (Fhb _).1 (Fhb _).2
          linarith
      · have hu : up n a ∉ G := by
          intro c
          refine hn ?_
          rw [hG, typical, mem_filter] at c ⊢
          have := size_up (K := K) ha
          exact ⟨mem_univ _, by omega⟩
        have f1 : Fh n = F K.none0 := if_neg hn
        have f2 : Fh (up n a) = F K.none0 := if_neg hu
        rw [f1, f2, sub_self]
        have := add_nonneg r0 (p2 n a)
        simpa using this
    have s1 : ∑ n, ∑ a, (if n ∈ G then P₁ n a else 0) = good / κ := by
      have : ∀ n, ∑ a, (if n ∈ G then P₁ n a else 0) = if n ∈ G then ∑ a, P₁ n a else 0 := by
        intro n
        split_ifs
        · rfl
        · exact sum_const_zero
      rw [sum_congr rfl fun n _ ↦ this n, sum_ite_mem, univ_inter, hgood, sum_div]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [sum_div, sum_filter]
    have s2 : ∑ n, ∑ a, P₂ n a ≤ Real.exp (1 - K.T / 250) * O ^ 2 := by
      have per : ∀ a, ∑ n, P₂ n a ≤ (∑ m ∈ Gᶜ, ν m * ((m a : ℕ) : ℝ)) * O ^ 2 := by
        intro a
        have e : ∑ n, P₂ n a = ∑ m ∈ Gᶜ with 0 < (m a : ℕ), ν m * ((m a : ℕ) : ℝ) * O ^ 2 := by
          rw [hP₂]
          dsimp only
          rw [← sum_filter]
          refine sum_bij' (fun n _ ↦ up n a) (fun n _ ↦ down n a) ?_ ?_ ?_ ?_ ?_
          · intro n hn
            rw [mem_filter] at hn ⊢
            exact ⟨hn.2.2, by rw [up_same hn.2.1]; omega⟩
          · intro m hm
            rw [mem_filter] at hm ⊢
            have := (m a).isLt
            refine ⟨mem_univ _, by rw [down_same]; omega, ?_⟩
            rw [up_down hm.2]
            exact hm.1
          · intro n hn
            exact down_up (mem_filter.1 hn).2.1
          · intro m hm
            exact up_down (mem_filter.1 hm).2
          · intro n hn
            rw [up_same (mem_filter.1 hn).2.1]
            push_cast
            ring
        rw [e, sum_mul]
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ ↦ ?_
        exact mul_nonneg (mul_nonneg (νpos m).le (Nat.cast_nonneg _)) (sq_nonneg _)
      rw [sum_comm]
      refine (sum_le_sum fun a _ ↦ per a).trans ?_
      rw [← sum_mul, sum_comm]
      refine mul_le_mul_of_nonneg_right (le_trans (sum_le_sum fun m _ ↦ ?_) νc) (sq_nonneg _)
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (νpos m).le
      have : ∑ a, (m a : ℕ) ≤ K.size m :=
        sum_le_sum fun a _ ↦ Nat.le_mul_of_pos_right _ (h.w_pos a)
      exact_mod_cast this
    rw [hBs]
    refine (sum_le_sum fun n _ ↦ sum_le_sum fun a _ ↦ split n a).trans ?_
    rw [sum_congr rfl fun n _ ↦ sum_add_distrib, sum_add_distrib, s1]
    linarith
  have var1 : variance K.law F ≤ κ * variance ν Fh + (∑ n ∈ Gᶜ, K.law n) * O ^ 2 := by
    refine (variance_le_sum lprob F m).trans ?_
    rw [← sum_add_sum_compl G]
    refine add_le_add ?_ ?_
    · have e : ∑ n ∈ G, K.law n * (F n - m) ^ 2 = κ * ∑ n ∈ G, ν n * (Fh n - m) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn ↦ ?_
        have : Fh n = F n := if_pos hn
        rw [prop n hn, this, mul_assoc]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ κpos.le
      exact sum_le_univ_sum_of_nonneg fun n ↦ mul_nonneg (νpos n).le (sq_nonneg _)
    · rw [sum_mul]
      refine sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (O2 n n m mb.1 mb.2) (law_nonneg h n)
  rw [en] at gap
  have var2 : variance ν Fh ≤ 2 * (good / κ + Real.exp (1 - K.T / 250) * O ^ 2) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left var2 κpos.le
  have h4 : κ * (2 * (good / κ + Real.exp (1 - K.T / 250) * O ^ 2)) =
      2 * good + 2 * κ * (Real.exp (1 - K.T / 250) * O ^ 2) := by
    field_simp
  have h5 := mul_le_mul_of_nonneg_right κ2
    (mul_nonneg (Real.exp_pos (1 - K.T / 250)).le (sq_nonneg O))
  have h6 := mul_le_mul_of_nonneg_right μc (sq_nonneg O)
  nlinarith

end Kinds

end ColdIsing.Words
