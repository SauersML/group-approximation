/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Defects
public import ColdIsingBox.Words.LogFact

/-!
# The law of the numbers of defects

Part (b) of Lemma 5 of the paper on surfaces. Letters are two signs, each of weight `P`, and defects
of the kinds `a`, with weight `p a`, duration `t a`, displacement `s a` and size `w a`. A word of
duration `T` and displacement `Y` with `n a` defects of kind `a` has `(T - k₂ ± (Y - k₃)) / 2` signs
of the two kinds, where `k₂` and `k₃` are the duration and the displacement of the defects. The law
of the numbers `n` satisfies a weak Poincaré inequality for births and deaths.

The paper cuts the potential smoothly and uses Stirling's formula. Here the logarithms of the
factorials are replaced by `clipFact`, which agrees with them on the typical set.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The kinds of defects and the data of the words. -/
structure Kinds (A : Type*) [Fintype A] where
  /-- the weight of a defect -/
  p : A → ℝ
  /-- its duration -/
  t : A → ℕ
  /-- its displacement -/
  s : A → ℤ
  /-- its size -/
  w : A → ℕ
  /-- the duration of the word -/
  T : ℕ
  /-- the displacement of the word -/
  Y : ℤ
  /-- the number of quiet letters at each end -/
  l₁ : ℕ
  /-- the largest size of a defect -/
  l : ℕ

namespace Kinds

variable (K : Kinds A)

/-- The weight of one sign. -/
noncomputable def P : ℝ := (1 - ∑ a, K.p a) / 2

/-- The assumptions of Lemma 5. -/
structure Good : Prop where
  p_pos : ∀ a, 0 < K.p a
  t_pos : ∀ a, 1 ≤ K.t a
  t_le : ∀ a, K.t a ≤ 2 * K.w a
  /-- `|(t ± s) / 2| ≤ w` -/
  s_le : ∀ a, |K.s a| + K.t a ≤ 2 * K.w a
  even_ts : ∀ a, Even ((K.t a : ℤ) + K.s a)
  w_pos : ∀ a, 1 ≤ K.w a
  w_le : ∀ a, K.w a ≤ K.l
  even_TY : Even ((K.T : ℤ) + K.Y)
  /-- the ends of the word may differ in height by a small part of the quiet stretches -/
  Y_le : |K.Y| ≤ 1 + (K.l₁ / 100 : ℕ)
  T_large : 1000 ≤ K.T
  l_le : 100 * K.l ≤ K.T
  l₁_le : 4 * K.l₁ ≤ K.T
  small : ∑ a, K.p a * Real.exp (30 * K.w a) ≤ 1 / 1000

/-- The largest size of the defects of a typical word. -/
def M : ℕ := K.T / 200

/-- The clipped logarithm of the factorial. -/
noncomputable def G (m : ℤ) : ℝ := clipFact (K.T / 4) (2 * K.T) m

/-- The potential, as a function of the number, the duration and the displacement of the
defects. -/
noncomputable def pot (x₁ x₂ x₃ : ℤ) : ℝ :=
  K.G (K.T - 2 * K.l₁ - x₂ + x₁) - K.G (K.T - 2 * K.l₁ - x₂) + K.G (K.T - x₂)
    - K.G ((K.T + K.Y - x₂ - x₃) / 2) - K.G ((K.T - K.Y - x₂ + x₃) / 2) - x₂ * Real.log K.P

section numbers

variable {N : ℕ}

/-- The number of defects. -/
def k₁ (_ : Kinds A) (n : A → Fin (N + 1)) : ℤ := ∑ a, ((n a : ℕ) : ℤ)

/-- Their duration. -/
def k₂ (n : A → Fin (N + 1)) : ℤ := ∑ a, ((n a : ℕ) : ℤ) * K.t a

/-- Their displacement. -/
def k₃ (n : A → Fin (N + 1)) : ℤ := ∑ a, ((n a : ℕ) : ℤ) * K.s a

/-- Their size. -/
def size (n : A → Fin (N + 1)) : ℕ := ∑ a, (n a : ℕ) * K.w a

end numbers

/-- The rate of the births of a defect of kind `a`. -/
noncomputable def birth (a : A) (n : A → Fin (K.T + 1)) : ℝ :=
  K.p a * Real.exp (K.pot (K.k₁ n + 1) (K.k₂ n + K.t a) (K.k₃ n + K.s a)
    - K.pot (K.k₁ n) (K.k₂ n) (K.k₃ n))

/-- The weight whose births and deaths have these rates. -/
noncomputable def clipped (n : A → Fin (K.T + 1)) : ℝ :=
  (∏ a, K.p a ^ (n a : ℕ) / (n a : ℕ).factorial) * Real.exp (K.pot (K.k₁ n) (K.k₂ n) (K.k₃ n))

/-- The true weight of the numbers `n`: the total weight of the words with these numbers of defects
and no defect among the first and last `l₁` letters. -/
noncomputable def exact (n : A → Fin (K.T + 1)) : ℝ :=
  if K.k₂ n + 2 * K.l₁ ≤ K.T ∧ 0 ≤ (K.T + K.Y - K.k₂ n - K.k₃ n) / 2 ∧
      0 ≤ (K.T - K.Y - K.k₂ n + K.k₃ n) / 2 then
    (∏ a, K.p a ^ (n a : ℕ) / (n a : ℕ).factorial) *
      (((K.T - 2 * K.l₁ - K.k₂ n + K.k₁ n).toNat.factorial : ℝ) /
        (K.T - 2 * K.l₁ - K.k₂ n).toNat.factorial) *
      ((K.T - K.k₂ n).toNat.choose ((K.T + K.Y - K.k₂ n - K.k₃ n) / 2).toNat) *
      K.P ^ (K.T - K.k₂ n).toNat
  else 0

/-- The law of the numbers of defects. -/
noncomputable def law (n : A → Fin (K.T + 1)) : ℝ := K.exact n / ∑ m, K.exact m

variable {K} (h : K.Good)
include h

theorem sum_p_le : ∑ a, K.p a ≤ 1 / 1000 := by
  refine le_trans (sum_le_sum fun a _ ↦ ?_) h.small
  exact le_mul_of_one_le_right (h.p_pos a).le (Real.one_le_exp (by positivity))

theorem P_bounds : 1 / 4 ≤ K.P ∧ K.P ≤ 1 / 2 := by
  have h1 := sum_p_le h
  have h2 : 0 ≤ ∑ a, K.p a := sum_nonneg fun a _ ↦ (h.p_pos a).le
  unfold P
  constructor <;> linarith

theorem P_pos : 0 < K.P := lt_of_lt_of_le (by norm_num) (P_bounds h).1

theorem lo_pos : 0 < K.T / 4 := by
  have := h.T_large
  omega

theorem abs_log_sub_log_T (y : ℝ) (h1 : ((K.T / 4 : ℕ) : ℝ) ≤ y) (h2 : y ≤ ((2 * K.T : ℕ) : ℝ)) :
    |Real.log y - Real.log K.T| ≤ 2 := by
  have hT := h.T_large
  have hTpos : (0 : ℝ) < K.T := by exact_mod_cast (show 0 < K.T by omega)
  have hlo : (K.T : ℝ) / 5 ≤ ((K.T / 4 : ℕ) : ℝ) := by
    have : K.T ≤ 5 * (K.T / 4) := by omega
    have : (K.T : ℝ) ≤ 5 * ((K.T / 4 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hy : (0 : ℝ) < y := lt_of_lt_of_le (by linarith) (hlo.trans h1)
  have he : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [e]
    nlinarith
  rw [abs_le]
  constructor
  · have : K.T ≤ Real.exp 2 * y := by nlinarith [hlo.trans h1]
    have h3 := Real.log_le_log hTpos this
    rw [Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp] at h3
    linarith
  · have h2' : y ≤ Real.exp 2 * K.T := by
      push_cast at h2
      nlinarith
    have h3 := Real.log_le_log hy h2'
    rw [Real.log_mul (Real.exp_pos _).ne' hTpos.ne', Real.log_exp] at h3
    linarith

theorem abs_G_sub (x k : ℤ) : |K.G (x + k) - K.G x - k * Real.log K.T| ≤ |(k : ℝ)| * 2 :=
  abs_clipFact_sub_sub (lo_pos h) (by omega) x k (abs_log_sub_log_T h)

theorem abs_G_second (x j k : ℤ) :
    |K.G (x + k + j) - K.G (x + k) - (K.G (x + j) - K.G x)| ≤
      |(k : ℝ)| * (|(j : ℝ)| * (1 / ((K.T / 4 : ℕ) : ℝ))) :=
  abs_clipFact_second (lo_pos h) (by omega) x j k

/-- The first differences of the potential. -/
theorem abs_pot_sub (a : A) (x₁ x₂ x₃ : ℤ) (hx : Even (x₂ + x₃)) :
    |K.pot (x₁ + 1) (x₂ + K.t a) (x₃ + K.s a) - K.pot x₁ x₂ x₃ - Real.log K.T| ≤ 24 * K.w a := by
  have ht := h.t_pos a
  have hs := abs_le.1 (show |K.s a| ≤ 2 * K.w a - K.t a by linarith [h.s_le a])
  have htw := h.t_le a
  obtain ⟨j, hj⟩ := h.even_ts a
  obtain ⟨i, hi⟩ := h.even_TY
  obtain ⟨r, hr⟩ := hx
  set hu : ℤ := j with hhu
  set hv : ℤ := K.t a - j with hhv
  have huw : |hu| ≤ (K.w a : ℤ) := abs_le.2 (by omega)
  have hvw : |hv| ≤ (K.w a : ℤ) := abs_le.2 (by omega)
  have eu : (K.T + K.Y - (x₂ + K.t a) - (x₃ + K.s a)) / 2 =
      (K.T + K.Y - x₂ - x₃) / 2 + -hu := by omega
  have ev : (K.T - K.Y - (x₂ + K.t a) + (x₃ + K.s a)) / 2 =
      (K.T - K.Y - x₂ + x₃) / 2 + -hv := by omega
  have e1 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t a) + (x₁ + 1) =
      (K.T - 2 * K.l₁ - x₂ + x₁) + (1 - K.t a) := by ring
  have e2 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t a) = (K.T - 2 * K.l₁ - x₂) + -K.t a := by ring
  have e3 : (K.T : ℤ) - (x₂ + K.t a) = (K.T - x₂) + -K.t a := by ring
  have b1 := abs_G_sub h (K.T - 2 * K.l₁ - x₂ + x₁) (1 - K.t a)
  have b2 := abs_G_sub h (K.T - 2 * K.l₁ - x₂) (-K.t a)
  have b3 := abs_G_sub h (K.T - x₂) (-K.t a)
  have b4 := abs_G_sub h ((K.T + K.Y - x₂ - x₃) / 2) (-hu)
  have b5 := abs_G_sub h ((K.T - K.Y - x₂ + x₃) / 2) (-hv)
  have htR : (1 : ℝ) ≤ K.t a := by exact_mod_cast ht
  have huR : |(hu : ℝ)| ≤ (K.w a : ℝ) := by exact_mod_cast huw
  have hvR : |(hv : ℝ)| ≤ (K.w a : ℝ) := by exact_mod_cast hvw
  have htwR : (K.t a : ℝ) ≤ 2 * (K.w a : ℝ) := by exact_mod_cast htw
  have huv : (hu : ℝ) + hv = K.t a := by
    have : hu + hv = K.t a := by omega
    exact_mod_cast this
  have c1 : |((1 - K.t a : ℤ) : ℝ)| = K.t a - 1 := by
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
  have c2 : |((-K.t a : ℤ) : ℝ)| = K.t a := by
    push_cast
    rw [abs_neg, Nat.abs_cast]
  have c4 : |((-hu : ℤ) : ℝ)| ≤ (K.w a : ℝ) := by
    push_cast
    rwa [abs_neg]
  have c5 : |((-hv : ℤ) : ℝ)| ≤ (K.w a : ℝ) := by
    push_cast
    rwa [abs_neg]
  rw [c1] at b1
  rw [c2] at b2 b3
  replace b4 := b4.trans (mul_le_mul_of_nonneg_right c4 zero_le_two)
  replace b5 := b5.trans (mul_le_mul_of_nonneg_right c5 zero_le_two)
  have hP := P_bounds h
  have hlog : -Real.log K.P ≤ 2 ∧ Real.log K.P ≤ 0 := by
    have hPpos := P_pos h
    refine ⟨?_, Real.log_nonpos hPpos.le (by linarith [hP.2])⟩
    have h4 : Real.log (1 / 4) ≤ Real.log K.P := Real.log_le_log (by norm_num) hP.1
    have h5 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have hlt1 : -(Real.log K.P * K.t a) ≤ 2 * K.t a := by nlinarith [hlog.1]
  have hlt0 : 0 ≤ -(Real.log K.P * K.t a) := by nlinarith [hlog.2]
  unfold pot
  rw [e1, e2, e3, eu, ev, abs_le]
  rw [abs_le] at b1 b2 b3 b4 b5
  have expand : ((x₂ + (K.t a : ℤ) : ℤ) : ℝ) * Real.log K.P =
      (x₂ : ℝ) * Real.log K.P + Real.log K.P * K.t a := by
    push_cast
    ring
  rw [expand]
  have hsum : (hu : ℝ) * Real.log K.T + hv * Real.log K.T = K.t a * Real.log K.T := by
    rw [← add_mul, huv]
  push_cast at b1 b2 b3 b4 b5 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

/-- The second differences of the potential. -/
theorem abs_pot_second (a b : A) (x₁ x₂ x₃ : ℤ) (hx : Even (x₂ + x₃)) :
    |(K.pot (x₁ + 1 + 1) (x₂ + K.t b + K.t a) (x₃ + K.s b + K.s a)
          - K.pot (x₁ + 1) (x₂ + K.t b) (x₃ + K.s b))
        - (K.pot (x₁ + 1) (x₂ + K.t a) (x₃ + K.s a) - K.pot x₁ x₂ x₃)|
      ≤ 100 * K.w a * K.w b / K.T := by
  have ht := h.t_pos a
  have ht' := h.t_pos b
  have hs := abs_le.1 (show |K.s a| ≤ 2 * K.w a - K.t a by linarith [h.s_le a])
  have hs' := abs_le.1 (show |K.s b| ≤ 2 * K.w b - K.t b by linarith [h.s_le b])
  have htw := h.t_le a
  have htw' := h.t_le b
  obtain ⟨j, hj⟩ := h.even_ts a
  obtain ⟨j', hj'⟩ := h.even_ts b
  obtain ⟨i, hi⟩ := h.even_TY
  obtain ⟨r, hr⟩ := hx
  set ha : ℤ := K.t a - j with hha
  set hb : ℤ := K.t b - j' with hhb
  have jw : |j| ≤ (K.w a : ℤ) := abs_le.2 (by omega)
  have jw' : |j'| ≤ (K.w b : ℤ) := abs_le.2 (by omega)
  have aw : |ha| ≤ (K.w a : ℤ) := abs_le.2 (by omega)
  have bw : |hb| ≤ (K.w b : ℤ) := abs_le.2 (by omega)
  set u : ℤ := (K.T + K.Y - x₂ - x₃) / 2 with hu
  set v : ℤ := (K.T - K.Y - x₂ + x₃) / 2 with hv
  have eu1 : (K.T + K.Y - (x₂ + K.t b + K.t a) - (x₃ + K.s b + K.s a)) / 2 = u + -j' + -j := by
    omega
  have eu2 : (K.T + K.Y - (x₂ + K.t b) - (x₃ + K.s b)) / 2 = u + -j' := by omega
  have eu3 : (K.T + K.Y - (x₂ + K.t a) - (x₃ + K.s a)) / 2 = u + -j := by omega
  have ev1 : (K.T - K.Y - (x₂ + K.t b + K.t a) + (x₃ + K.s b + K.s a)) / 2 = v + -hb + -ha := by
    omega
  have ev2 : (K.T - K.Y - (x₂ + K.t b) + (x₃ + K.s b)) / 2 = v + -hb := by omega
  have ev3 : (K.T - K.Y - (x₂ + K.t a) + (x₃ + K.s a)) / 2 = v + -ha := by omega
  set y : ℤ := K.T - 2 * K.l₁ - x₂ + x₁ with hy
  set z : ℤ := K.T - 2 * K.l₁ - x₂ with hz
  set m : ℤ := K.T - x₂ with hm
  have f1 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t b + K.t a) + (x₁ + 1 + 1) =
      y + (1 - K.t b) + (1 - K.t a) := by omega
  have f2 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t b) + (x₁ + 1) = y + (1 - K.t b) := by omega
  have f3 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t a) + (x₁ + 1) = y + (1 - K.t a) := by omega
  have g1 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t b + K.t a) = z + -K.t b + -K.t a := by omega
  have g2 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t b) = z + -K.t b := by omega
  have g3 : (K.T : ℤ) - 2 * K.l₁ - (x₂ + K.t a) = z + -K.t a := by omega
  have k1 : (K.T : ℤ) - (x₂ + K.t b + K.t a) = m + -K.t b + -K.t a := by omega
  have k2 : (K.T : ℤ) - (x₂ + K.t b) = m + -K.t b := by omega
  have k3 : (K.T : ℤ) - (x₂ + K.t a) = m + -K.t a := by omega
  set c : ℝ := 1 / ((K.T / 4 : ℕ) : ℝ) with hc
  have c0 : 0 ≤ c := by positivity
  have htR : (1 : ℝ) ≤ K.t a := by exact_mod_cast ht
  have htR' : (1 : ℝ) ≤ K.t b := by exact_mod_cast ht'
  have bound : ∀ (x i k : ℤ) (I J : ℝ), |(i : ℝ)| ≤ I → |(k : ℝ)| ≤ J →
      |K.G (x + k + i) - K.G (x + k) - (K.G (x + i) - K.G x)| ≤ J * (I * c) := by
    intro x i k I J hI hJ
    refine (abs_G_second h x i k).trans (mul_le_mul hJ (mul_le_mul_of_nonneg_right hI c0)
      (by positivity) ((abs_nonneg _).trans hJ))
  have n1 : ∀ n : ℕ, 1 ≤ n → |((1 - n : ℤ) : ℝ)| ≤ n := by
    intro n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have n2 : ∀ n : ℕ, |((-n : ℤ) : ℝ)| ≤ n := by
    intro n
    push_cast
    rw [abs_neg, Nat.abs_cast]
  have n3 : ∀ (i : ℤ) (n : ℕ), |i| ≤ n → |((-i : ℤ) : ℝ)| ≤ n := by
    intro i n hi
    have h1 : |(i : ℝ)| ≤ n := by exact_mod_cast hi
    push_cast
    rwa [abs_neg]
  have b1 := bound y (1 - K.t a) (1 - K.t b) _ _ (n1 _ ht) (n1 _ ht')
  have b2 := bound z (-K.t a) (-K.t b) _ _ (n2 _) (n2 _)
  have b3 := bound m (-K.t a) (-K.t b) _ _ (n2 _) (n2 _)
  have b4 := bound u (-j) (-j') (K.w a) (K.w b) (n3 _ _ jw) (n3 _ _ jw')
  have b5 := bound v (-ha) (-hb) (K.w a) (K.w b) (n3 _ _ aw) (n3 _ _ bw)
  have main : (K.t b : ℝ) * (K.t a * c) * 3 + (K.w b : ℝ) * (K.w a * c) * 2 ≤
      100 * K.w a * K.w b / K.T := by
    have hT := h.T_large
    have hTpos : (0 : ℝ) < K.T := by exact_mod_cast (show 0 < K.T by omega)
    have hc5 : c ≤ 5 / K.T := by
      rw [hc, div_le_div_iff₀ (by exact_mod_cast lo_pos h) hTpos, one_mul]
      exact_mod_cast (show K.T ≤ 5 * (K.T / 4) by omega)
    have w1 : (K.t a : ℝ) ≤ 2 * K.w a := by exact_mod_cast h.t_le a
    have w2 : (K.t b : ℝ) ≤ 2 * K.w b := by exact_mod_cast h.t_le b
    have : (K.t b : ℝ) * (K.t a * c) ≤ (2 * K.w b) * ((2 * K.w a) * (5 / K.T)) :=
      mul_le_mul w2 (mul_le_mul w1 hc5 c0 (by positivity)) (by positivity) (by positivity)
    have this' : (K.w b : ℝ) * (K.w a * c) ≤ K.w b * (K.w a * (5 / K.T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc5 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have nn : (0 : ℝ) ≤ K.w a * K.w b / K.T := by positivity
    calc (K.t b : ℝ) * (K.t a * c) * 3 + (K.w b : ℝ) * (K.w a * c) * 2
        ≤ (2 * K.w b) * ((2 * K.w a) * (5 / K.T)) * 3 + K.w b * (K.w a * (5 / K.T)) * 2 := by
          linarith
      _ = 70 * (K.w a * K.w b / K.T) := by ring
      _ ≤ 100 * (K.w a * K.w b / K.T) := by linarith
      _ = 100 * K.w a * K.w b / K.T := by ring
  refine le_trans ?_ main
  unfold pot
  rw [f1, f2, f3, g1, g2, g3, k1, k2, k3, eu1, eu2, eu3, ev1, ev2, ev3, ← hu, ← hv, ← hy, ← hz,
    ← hm]
  rw [abs_le] at b1 b2 b3 b4 b5 ⊢
  have lin : (((x₂ + K.t b + K.t a : ℤ) : ℝ)) * Real.log K.P - ((x₂ + K.t b : ℤ) : ℝ) * Real.log K.P
      - (((x₂ + K.t a : ℤ) : ℝ) * Real.log K.P - (x₂ : ℝ) * Real.log K.P) = 0 := by
    push_cast
    ring
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

theorem even_k (n : A → Fin (K.T + 1)) : Even (K.k₂ n + K.k₃ n) := by
  unfold k₂ k₃
  rw [← sum_add_distrib]
  refine Finset.even_sum _ fun a _ ↦ ?_
  rw [← mul_add]
  exact (h.even_ts a).mul_left _

theorem birth_nonneg (a : A) (n : A → Fin (K.T + 1)) : 0 ≤ K.birth a n :=
  mul_nonneg (h.p_pos a).le (Real.exp_pos _).le

/-- The birth rates are at most `T p e^(24 w)`. -/
theorem birth_le (a : A) (n : A → Fin (K.T + 1)) :
    K.birth a n ≤ K.T * K.p a * Real.exp (24 * K.w a) := by
  have hT := h.T_large
  have hTpos : (0 : ℝ) < K.T := by exact_mod_cast (show 0 < K.T by omega)
  have h1 := (abs_le.1 (abs_pot_sub h a (K.k₁ n) _ _ (even_k h n))).2
  unfold birth
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (show _ ≤ Real.log K.T + 24 * K.w a by linarith)) (h.p_pos a).le) (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_log hTpos]
  ring

end Kinds

end ColdIsing.Words
