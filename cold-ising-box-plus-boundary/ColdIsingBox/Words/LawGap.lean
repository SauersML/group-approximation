/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Law

/-!
# The weak Poincare inequality for the numbers of defects

Part (b) of Lemma 5 of the paper on surfaces: `Kinds.variance_law_le`. The births and deaths with
the clipped rates have gap `1/2`; numbers of size more than `T / 200` are exponentially unlikely,
both for the chain and for the true law; and on the other numbers the two laws are proportional.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] {K : Kinds A}

/-- The typical numbers of defects. -/
def typical (K : Kinds A) : Finset (A → Fin (K.T + 1)) := univ.filter fun n ↦ K.size n ≤ K.M

/-- No defect. -/
def none0 (K : Kinds A) : A → Fin (K.T + 1) := fun _ ↦ 0

theorem sum_up {N : ℕ} {n : A → Fin (N + 1)} {a : A} (ha : (n a : ℕ) < N) (g : A → ℤ) :
    ∑ c, ((up n a c : ℕ) : ℤ) * g c = (∑ c, ((n c : ℕ) : ℤ) * g c) + g a := by
  have e : ∀ c, ((up n a c : ℕ) : ℤ) * g c = ((n c : ℕ) : ℤ) * g c + if c = a then g a else 0 := by
    intro c
    by_cases hc : c = a
    · subst hc
      rw [up_same ha, if_pos rfl]
      push_cast
      ring
    · rw [up_other _ hc, if_neg hc, add_zero]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem k₁_up {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T) :
    K.k₁ (up n a) = K.k₁ n + 1 := by
  have h := sum_up ha fun _ ↦ 1
  simp only [mul_one] at h
  unfold k₁
  exact h

theorem k₂_up {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T) :
    K.k₂ (up n a) = K.k₂ n + K.t a := sum_up ha fun c ↦ (K.t c : ℤ)

theorem k₃_up {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T) :
    K.k₃ (up n a) = K.k₃ n + K.s a := sum_up ha K.s

theorem size_up {N : ℕ} {n : A → Fin (N + 1)} {a : A} (ha : (n a : ℕ) < N) :
    K.size (up n a) = K.size n + K.w a := by
  have h := sum_up ha fun c ↦ (K.w c : ℤ)
  unfold size
  exact_mod_cast h

variable (h : K.Good)
include h

theorem clipped_pos (n : A → Fin (K.T + 1)) : 0 < K.clipped n :=
  mul_pos (prod_pos fun a _ ↦ div_pos (pow_pos (h.p_pos a) _)
    (by exact_mod_cast Nat.factorial_pos _)) (Real.exp_pos _)

theorem prod_up {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T) :
    (∏ c, K.p c ^ (up n a c : ℕ) / ((up n a c : ℕ).factorial : ℝ)) * ((n a : ℕ) + 1) =
      (∏ c, K.p c ^ (n c : ℕ) / ((n c : ℕ).factorial : ℝ)) * K.p a := by
  rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a)]
  have e : ∏ c ∈ univ.erase a, K.p c ^ (up n a c : ℕ) / ((up n a c : ℕ).factorial : ℝ) =
      ∏ c ∈ univ.erase a, K.p c ^ (n c : ℕ) / ((n c : ℕ).factorial : ℝ) :=
    prod_congr rfl fun c hc ↦ by rw [up_other _ (mem_erase.1 hc).1]
  rw [e, up_same ha, pow_succ, Nat.factorial_succ]
  have h1 : (((n a : ℕ).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (n a : ℕ).factorial_ne_zero
  have h2 : ((n a : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- Detailed balance for the clipped weight. -/
theorem clipped_balance {n : A → Fin (K.T + 1)} {a : A} (ha : (n a : ℕ) < K.T) :
    K.clipped n * K.birth a n = K.clipped (up n a) * ((n a : ℕ) + 1) := by
  unfold clipped birth
  rw [k₁_up ha, k₂_up ha, k₃_up ha]
  have h1 := prod_up h ha
  have e : ∀ x y : ℝ, Real.exp x * Real.exp (y - x) = Real.exp y := by
    intro x y
    rw [← Real.exp_add, add_sub_cancel]
  set V := K.pot (K.k₁ n) (K.k₂ n) (K.k₃ n)
  set W := K.pot (K.k₁ n + 1) (K.k₂ n + K.t a) (K.k₃ n + K.s a)
  set Q := ∏ c, K.p c ^ (n c : ℕ) / ((n c : ℕ).factorial : ℝ)
  set R := ∏ c, K.p c ^ (up n a c : ℕ) / ((up n a c : ℕ).factorial : ℝ)
  calc Q * Real.exp V * (K.p a * Real.exp (W - V))
      = Q * K.p a * (Real.exp V * Real.exp (W - V)) := by ring
    _ = R * ((n a : ℕ) + 1) * Real.exp W := by rw [e, h1]
    _ = R * Real.exp W * ((n a : ℕ) + 1) := by ring

theorem abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hz)), abs_of_nonneg hz]
    have h1 := Real.add_one_le_exp (-z)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos z).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 hz)), abs_of_nonpos hz]
    have h1 := Real.add_one_le_exp z
    have h2 : (1 : ℝ) ≤ Real.exp (-z) := Real.one_le_exp (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ -z by linarith)
    linarith

/-- Adding one small defect changes the birth rates little. -/
theorem sum_birth_sub_le (n : A → Fin (K.T + 1)) (b : A) (hb : (n b : ℕ) < K.T) :
    ∑ a, (K.w a : ℝ) * |K.birth a (up n b) - K.birth a n| ≤ (K.w b : ℝ) / 2 := by
  have hT := h.T_large
  have hTpos : (0 : ℝ) < K.T := by exact_mod_cast (show 0 < K.T by omega)
  have key : ∀ a, (K.w a : ℝ) * |K.birth a (up n b) - K.birth a n| ≤
      200 * K.w b * (K.p a * Real.exp (30 * K.w a)) := by
    intro a
    obtain ⟨z, hz⟩ : ∃ z, z = (K.pot (K.k₁ n + 1 + 1) (K.k₂ n + K.t b + K.t a)
          (K.k₃ n + K.s b + K.s a) - K.pot (K.k₁ n + 1) (K.k₂ n + K.t b) (K.k₃ n + K.s b))
        - (K.pot (K.k₁ n + 1) (K.k₂ n + K.t a) (K.k₃ n + K.s a)
          - K.pot (K.k₁ n) (K.k₂ n) (K.k₃ n)) := ⟨_, rfl⟩
    have e : K.birth a (up n b) = K.birth a n * Real.exp z := by
      unfold birth
      rw [k₁_up hb, k₂_up hb, k₃_up hb, mul_assoc, ← Real.exp_add, hz]
      congr 2
      ring
    have zb : |z| ≤ 100 * K.w a * K.w b / K.T := by
      rw [hz]
      exact abs_pot_second h a b _ _ _ (even_k h n)
    have wa : (0 : ℝ) ≤ K.w a := Nat.cast_nonneg _
    have zw : |z| ≤ K.w a := by
      refine zb.trans ?_
      rw [div_le_iff₀ hTpos]
      have : 100 * K.w b ≤ K.T := le_trans (Nat.mul_le_mul_left _ (h.w_le b)) h.l_le
      have h' : (100 : ℝ) * K.w b ≤ K.T := by exact_mod_cast this
      nlinarith
    have hd : |K.birth a (up n b) - K.birth a n| ≤
        (K.T * K.p a * Real.exp (24 * K.w a)) *
          (100 * K.w a * K.w b / K.T * Real.exp (K.w a)) := by
      rw [e, show K.birth a n * Real.exp z - K.birth a n = K.birth a n * (Real.exp z - 1) by ring,
        abs_mul, abs_of_nonneg (birth_nonneg h a n)]
      refine mul_le_mul (birth_le h a n) ((abs_exp_sub_one_le h z).trans ?_) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hTpos.le (h.p_pos a).le) (Real.exp_pos _).le)
      exact mul_le_mul zb (Real.exp_le_exp.2 zw) (Real.exp_pos _).le
        (div_nonneg (by positivity) hTpos.le)
    refine (mul_le_mul_of_nonneg_left hd wa).trans ?_
    have sq : (K.w a : ℝ) * K.w a ≤ 2 * Real.exp (K.w a) := by
      have := Real.quadratic_le_exp_of_nonneg wa
      nlinarith
    have ex : Real.exp (24 * K.w a) * (Real.exp (K.w a) * Real.exp (K.w a)) ≤
        Real.exp (30 * K.w a) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have c0 : (0 : ℝ) ≤ 100 * K.w b * K.p a * Real.exp (24 * K.w a) * Real.exp (K.w a) := by
      have := (h.p_pos a).le
      positivity
    calc (K.w a : ℝ) * ((K.T * K.p a * Real.exp (24 * K.w a)) *
          (100 * K.w a * K.w b / K.T * Real.exp (K.w a)))
        = (100 * K.w b * K.p a * Real.exp (24 * K.w a) * Real.exp (K.w a)) *
            ((K.w a : ℝ) * K.w a) := by
          field_simp
      _ ≤ (100 * K.w b * K.p a * Real.exp (24 * K.w a) * Real.exp (K.w a)) *
            (2 * Real.exp (K.w a)) := mul_le_mul_of_nonneg_left sq c0
      _ = 200 * K.w b * K.p a *
            (Real.exp (24 * K.w a) * (Real.exp (K.w a) * Real.exp (K.w a))) := by ring
      _ ≤ 200 * K.w b * K.p a * Real.exp (30 * K.w a) := by
          have := (h.p_pos a).le
          exact mul_le_mul_of_nonneg_left ex (by positivity)
      _ = 200 * K.w b * (K.p a * Real.exp (30 * K.w a)) := by ring
  refine (sum_le_sum fun a _ ↦ key a).trans ?_
  rw [← mul_sum]
  have wb : (0 : ℝ) ≤ K.w b := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left h.small (by positivity)).trans ?_
  linarith

omit h in
theorem sum_prod_pow_le (x : A → ℝ) (hx : ∀ a, 0 ≤ x a) (N : ℕ) :
    ∑ n : A → Fin (N + 1), ∏ a, x a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) ≤
      Real.exp (∑ a, x a) := by
  rw [← Fintype.prod_sum fun a (k : Fin (N + 1)) ↦ x a ^ (k : ℕ) / ((k : ℕ).factorial : ℝ),
    Real.exp_sum]
  refine prod_le_prod₀ (fun a _ ↦ sum_nonneg fun k _ ↦ ?_) fun a _ ↦ ?_
  · exact div_nonneg (pow_nonneg (hx a) _) (Nat.cast_nonneg _)
  · rw [Fin.sum_univ_eq_sum_range fun k ↦ x a ^ k / (k.factorial : ℝ)]
    exact Real.sum_le_exp_of_nonneg (hx a) _

/-- The clipped weight is dominated by a product of Poisson weights. -/
theorem clipped_le (n : A → Fin (K.T + 1)) :
    K.clipped n ≤ K.clipped K.none0 *
      ∏ a, (K.T * K.p a * Real.exp (24 * K.w a)) ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) := by
  set lam : A → ℝ := fun a ↦ K.T * K.p a * Real.exp (24 * K.w a) with hlam
  have lam0 : ∀ a, 0 ≤ lam a := fun a ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.p_pos a).le) (Real.exp_pos _).le
  obtain ⟨m, hm⟩ : ∃ m, ∑ a, (n a : ℕ) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases h0 : n = K.none0
    · have : ∏ a, lam a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) = 1 :=
        prod_eq_one fun a _ ↦ by rw [h0]; simp [none0]
      change K.clipped n ≤ K.clipped K.none0 *
        ∏ a, lam a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ)
      rw [this, mul_one, h0]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
    have ha' : 0 < (n a : ℕ) := Nat.pos_of_ne_zero fun c ↦ ha (Fin.ext c)
    set d := down n a with hd
    have hda : (d a : ℕ) = n a - 1 := down_same n a
    have hlt : (d a : ℕ) < K.T := by
      have := (n a).isLt
      omega
    have hup : up d a = n := up_down ha'
    have hsum : ∑ c, (d c : ℕ) < m := by
      rw [← hm]
      refine sum_lt_sum (fun c _ ↦ ?_) ⟨a, mem_univ _, by omega⟩
      by_cases hc : c = a
      · rw [hc]
        omega
      · rw [hd, down_other _ hc]
    have h1 := ih _ hsum d rfl
    have b := clipped_balance h hlt
    rw [hup] at b
    have hna : (((d a : ℕ) : ℝ) + 1) = (n a : ℕ) := by
      exact_mod_cast (show (d a : ℕ) + 1 = (n a : ℕ) by omega)
    rw [hna] at b
    have prod : (∏ c, lam c ^ (n c : ℕ) / ((n c : ℕ).factorial : ℝ)) * (n a : ℕ) =
        (∏ c, lam c ^ (d c : ℕ) / ((d c : ℕ).factorial : ℝ)) * lam a := by
      rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a)]
      have e : ∏ c ∈ univ.erase a, lam c ^ (d c : ℕ) / ((d c : ℕ).factorial : ℝ) =
          ∏ c ∈ univ.erase a, lam c ^ (n c : ℕ) / ((n c : ℕ).factorial : ℝ) :=
        prod_congr rfl fun c hc ↦ by rw [hd, down_other _ (mem_erase.1 hc).1]
      have hn : (n a : ℕ) = (d a : ℕ) + 1 := by omega
      rw [e, hn, pow_succ, Nat.factorial_succ]
      have h1 : (((d a : ℕ).factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (d a : ℕ).factorial_ne_zero
      have h2 : ((d a : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    have hpos : (0 : ℝ) < (n a : ℕ) := by exact_mod_cast ha'
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← b, mul_assoc, prod, ← mul_assoc]
    exact mul_le_mul h1 (birth_le h a d) (birth_nonneg h a d)
      (mul_nonneg (clipped_pos h _).le
        (prod_nonneg fun c _ ↦ div_nonneg (pow_nonneg (lam0 c) _) (Nat.cast_nonneg _)))

omit h in
theorem exp_mul_size {N : ℕ} (θ : ℝ) (n : A → Fin (N + 1)) :
    Real.exp (θ * K.size n) = ∏ a, Real.exp (θ * K.w a) ^ (n a : ℕ) := by
  unfold size
  rw [Nat.cast_sum, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem M_bound : (K.T : ℝ) / 200 - 1 ≤ K.M := by
  have : K.T ≤ 200 * K.M + 200 := by
    unfold M
    omega
  have h' : (K.T : ℝ) ≤ 200 * K.M + 200 := by exact_mod_cast this
  linarith

/-- The clipped weight of the untypical numbers. -/
theorem sum_clipped_untypical :
    ∑ n ∈ K.typicalᶜ, K.clipped n * K.size n ≤
      K.clipped K.none0 * Real.exp (1 - K.T / 250) := by
  set lam : A → ℝ := fun a ↦ K.T * K.p a * Real.exp (24 * K.w a) * Real.exp (2 * K.w a) with hlam
  have lam0 : ∀ a, 0 ≤ lam a := fun a ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.p_pos a).le) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have c0 := (clipped_pos h K.none0).le
  have key : ∀ n ∈ K.typicalᶜ, K.clipped n * K.size n ≤
      K.clipped K.none0 * Real.exp (-K.M) *
        ∏ a, lam a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) := by
    intro n hn
    have hM : (K.M : ℝ) ≤ K.size n := by
      have : ¬K.size n ≤ K.M := by simpa [typical] using hn
      exact_mod_cast (show K.M ≤ K.size n by omega)
    have h1 : (K.size n : ℝ) ≤ Real.exp (-K.M) * Real.exp (2 * K.size n) := by
      rw [← Real.exp_add]
      have := Real.add_one_le_exp (K.size n : ℝ)
      refine le_trans (by linarith : (K.size n : ℝ) ≤ Real.exp (K.size n)) (Real.exp_le_exp.2 ?_)
      linarith
    have h2 : ∏ a, lam a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) =
        (∏ a, (K.T * K.p a * Real.exp (24 * K.w a)) ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ)) *
          Real.exp (2 * K.size n) := by
      rw [exp_mul_size, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ ↦ ?_
      rw [hlam]
      dsimp only
      rw [mul_pow]
      ring
    rw [h2]
    refine (mul_le_mul (clipped_le h n) h1 (Nat.cast_nonneg _) (mul_nonneg c0
      (prod_nonneg fun a _ ↦ div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (h.p_pos a).le) (Real.exp_pos _).le) _) (Nat.cast_nonneg _)))).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  have hsum : ∑ a, lam a ≤ K.T / 1000 := by
    have e : ∀ a, lam a ≤ K.T * (K.p a * Real.exp (30 * K.w a)) := by
      intro a
      have w0 : (0 : ℝ) ≤ K.w a := Nat.cast_nonneg _
      have : Real.exp (24 * K.w a) * Real.exp (2 * K.w a) ≤ Real.exp (30 * K.w a) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      rw [hlam]
      dsimp only
      rw [mul_assoc, ← mul_assoc (K.T : ℝ)]
      exact mul_le_mul_of_nonneg_left this (mul_nonneg (Nat.cast_nonneg _) (h.p_pos a).le)
    refine (sum_le_sum fun a _ ↦ e a).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  have htot : ∑ n ∈ K.typicalᶜ, ∏ a, lam a ^ (n a : ℕ) / ((n a : ℕ).factorial : ℝ) ≤
      Real.exp (K.T / 1000) := by
    refine le_trans (sum_le_univ_sum_of_nonneg fun n ↦ prod_nonneg fun a _ ↦
      div_nonneg (pow_nonneg (lam0 a) _) (Nat.cast_nonneg _)) ?_
    exact (sum_prod_pow_le lam lam0 K.T).trans (Real.exp_le_exp.2 hsum)
  refine (mul_le_mul_of_nonneg_left htot (mul_nonneg c0 (Real.exp_pos _).le)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) c0
  have := M_bound h
  linarith

/-- On the typical set the numbers are as they should be. -/
theorem typical_bounds {n : A → Fin (K.T + 1)} (hn : n ∈ K.typical) :
    0 ≤ K.k₁ n ∧ K.k₁ n ≤ K.k₂ n ∧ |K.k₃ n| ≤ (K.T : ℤ) / 100 ∧ 100 * K.k₂ n ≤ K.T := by
  have hs : K.size n ≤ K.M := by simpa [typical] using hn
  have h2 : K.k₂ n ≤ 2 * (K.size n : ℤ) := by
    unfold k₂ size
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    have : (K.t a : ℤ) ≤ 2 * K.w a := by exact_mod_cast h.t_le a
    nlinarith [Int.natCast_nonneg (n a : ℕ)]
  refine ⟨sum_nonneg fun a _ ↦ Int.natCast_nonneg _, sum_le_sum fun a _ ↦ ?_, ?_, ?_⟩
  · have : (1 : ℤ) ≤ K.t a := by exact_mod_cast h.t_pos a
    nlinarith [Int.natCast_nonneg (n a : ℕ)]
  · have h3 : |K.k₃ n| ≤ 2 * (K.size n : ℤ) := by
      unfold k₃ size
      push_cast
      rw [mul_sum]
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul, Nat.abs_cast]
      have s : |K.s a| ≤ 2 * (K.w a : ℤ) := by
        linarith [h.s_le a, Int.natCast_nonneg (K.t a)]
      exact (mul_le_mul_of_nonneg_left s (Int.natCast_nonneg _)).trans_eq (by ring)
    have : 200 * K.M ≤ K.T := Nat.mul_div_le _ _
    omega
  · have : 200 * K.M ≤ K.T := Nat.mul_div_le _ _
    omega

/-- On the typical set the true weight is proportional to the clipped weight. -/
theorem exact_eq {n : A → Fin (K.T + 1)} (hn : n ∈ K.typical) :
    K.exact n = K.P ^ K.T / ((K.T / 4).factorial : ℝ) * K.clipped n := by
  obtain ⟨b1, b2, b3, b4⟩ := typical_bounds h hn
  have b3' := abs_le.1 b3
  have hT := h.T_large
  have hl := h.l₁_le
  have hY := abs_le.1 h.Y_le
  obtain ⟨i, hi⟩ := h.even_TY
  obtain ⟨r, hr⟩ := even_k h n
  set x₁ := K.k₁ n with hx1
  set x₂ := K.k₂ n with hx2
  set x₃ := K.k₃ n with hx3
  set u : ℤ := (K.T + K.Y - x₂ - x₃) / 2 with hu
  set v : ℤ := (K.T - K.Y - x₂ + x₃) / 2 with hv
  set y : ℤ := K.T - 2 * K.l₁ - x₂ with hy
  set m : ℤ := K.T - x₂ with hm
  have huv : u + v = m := by omega
  have u0 : (K.T / 4 : ℕ) ≤ u := by omega
  have v0 : (K.T / 4 : ℕ) ≤ v := by omega
  have hG : ∀ z : ℤ, (K.T / 4 : ℕ) ≤ z → z ≤ (2 * K.T : ℕ) →
      K.G z = Real.log z.toNat.factorial - Real.log (K.T / 4).factorial :=
    fun z h1 h2 ↦ clipFact_of_mem h1 h2
  have hcond : x₂ + 2 * K.l₁ ≤ K.T ∧ 0 ≤ u ∧ 0 ≤ v := by omega
  unfold exact clipped
  rw [← hx1, ← hx2, ← hx3, ← hu, ← hv, ← hy, ← hm, if_pos hcond]
  unfold pot
  rw [← hy, ← hm, ← hu, ← hv, hG (y + x₁) (by omega) (by omega), hG y (by omega) (by omega),
    hG m (by omega) (by omega), hG u u0 (by omega), hG v v0 (by omega)]
  have fpos : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k ↦ by exact_mod_cast k.factorial_pos
  have hPpos := P_pos h
  have echoose : ((m.toNat.choose u.toNat : ℕ) : ℝ) =
      (m.toNat.factorial : ℝ) / ((u.toNat.factorial : ℝ) * v.toNat.factorial) := by
    have hle : u.toNat ≤ m.toNat := by omega
    have hsub : m.toNat - u.toNat = v.toNat := by omega
    rw [Nat.cast_choose ℝ hle, hsub]
  have ePm : K.P ^ m.toNat = K.P ^ K.T * Real.exp (-((x₂ : ℝ) * Real.log K.P)) := by
    have hm' : K.T = m.toNat + x₂.toNat := by omega
    have ex : Real.exp ((x₂ : ℝ) * Real.log K.P) = K.P ^ x₂.toNat := by
      have : ((x₂.toNat : ℕ) : ℝ) = (x₂ : ℝ) := by
        have : ((x₂.toNat : ℕ) : ℤ) = x₂ := by omega
        exact_mod_cast this
      rw [← this, Real.exp_nat_mul, Real.exp_log hPpos]
    rw [Real.exp_neg, ex]
    conv_rhs => rw [show K.P ^ K.T = K.P ^ m.toNat * K.P ^ x₂.toNat by rw [← pow_add, ← hm']]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hPpos.ne'), mul_one]
  have eV : ∀ a b c d e f g : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
      Real.exp (Real.log a - Real.log f - (Real.log b - Real.log f) + (Real.log c - Real.log f)
        - (Real.log d - Real.log f) - (Real.log e - Real.log f) - g) =
      a / b * (c / (d * e)) * f * Real.exp (-g) := by
    intro a b c d e f g ha hb hc hd he hf
    have : Real.log a - Real.log f - (Real.log b - Real.log f) + (Real.log c - Real.log f)
        - (Real.log d - Real.log f) - (Real.log e - Real.log f) - g =
        Real.log (a / b * (c / (d * e)) * f) + -g := by
      rw [Real.log_mul (by positivity) hf.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_div ha.ne' hb.ne', Real.log_div hc.ne' (by positivity),
        Real.log_mul hd.ne' he.ne']
      ring
    rw [this, Real.exp_add, Real.exp_log (by positivity)]
  rw [eV _ _ _ _ _ _ _ (fpos _) (fpos _) (fpos _) (fpos _) (fpos _) (fpos _), echoose, ePm]
  have := (fpos (K.T / 4)).ne'
  field_simp

end Kinds

end ColdIsing.Words
