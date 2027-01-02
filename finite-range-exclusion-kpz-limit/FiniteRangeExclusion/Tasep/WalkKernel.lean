/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.KernelEq
public import FiniteRangeExclusion.Tasep.Steep

/-!
# The conjugated kernel

The determinantal formula with a kernel made of the two scaled integrals, a walk with geometric
steps stopped above the starting positions, and the transition probabilities of that walk.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Tasep

/-- `E[B(τ, w_τ)]` for the walk with steps `-1 - s` of probability `2^(-s-1)`, started at `w` at
level `j` and stopped at the first level with `y j < w`; `n` is the number of levels left. -/
noncomputable def walkSum (y : ℕ → ℤ) (B : ℕ → ℤ → ℝ) : ℕ → ℕ → ℤ → ℝ
  | 0, _, _ => 0
  | n + 1, j, w => if y j < w then B j w
      else ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 1) * walkSum y B n (j + 1) (w - 1 - s)

/-- The scaled polynomial at level `j`. -/
noncomputable def Bfun (t : ℝ) (m' : ℕ) (v' : ℤ) (j : ℕ) (w : ℤ) : ℝ :=
  (-1) ^ (m' - j) * Real.exp (-t / 2) * (2 : ℝ) ^ (v' - w) * Sbar t (m' - j) w v'

/-- The scaled Poisson difference. -/
noncomputable def Afun (t : ℝ) (m : ℕ) (x : ℤ) : ℝ :=
  (-1) ^ (m + 1) * Real.exp (t / 2) * (2 : ℝ) ^ (-x) * F (-((m + 1 : ℕ) : ℤ)) t x

theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem Afun_eq_core {r : ℝ} (hr : 0 < r) (t : ℝ) (m : ℕ) (x : ℤ) :
    (Afun t m x : ℂ) = core (m + 1) (-x - (m + 1 : ℕ)) t r := by
  have h := F_eq_core hr t (m + 1) x
  unfold Afun
  push_cast at h ⊢
  rw [h]
  have e1 : ((-1 : ℂ)) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have e2 : Complex.exp ((t : ℂ) / 2) * Complex.exp (-t / 2) = 1 := by
    rw [← Complex.exp_add, show (t : ℂ) / 2 + -t / 2 = 0 by ring, Complex.exp_zero]
  have e3 : (2 : ℂ) ^ (-x) * (2 : ℂ) ^ x = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  linear_combination (core (m + 1) (-x - ((m : ℤ) + 1)) t r)
    * (Complex.exp ((t : ℂ) / 2) * Complex.exp (-t / 2) * ((2 : ℂ) ^ (-x) * 2 ^ x)) * e1
    + (core (m + 1) (-x - ((m : ℤ) + 1)) t r) * ((2 : ℂ) ^ (-x) * 2 ^ x) * e2
    + (core (m + 1) (-x - ((m : ℤ) + 1)) t r) * e3

theorem Bfun_eq_core {r : ℝ} (h0 : 0 < r) (h2 : r < 2) (t : ℝ) (m' : ℕ) (v' : ℤ) (j : ℕ) (w : ℤ)
    (hk : 0 ≤ v' - w + (m' - j : ℕ)) :
    (Bfun t m' v' j w : ℂ)
      = core (v' - w + (m' - j : ℕ)).toNat (-((m' - j : ℕ) : ℤ)) t r := by
  have h := Sbar_eq_core h0 h2 t (m' - j) w v' hk
  set k := m' - j with hk'
  unfold Bfun
  rw [← hk']
  push_cast
  rw [h]
  set C := core (v' - w + k).toNat (-(k : ℤ)) t r
  have e1 : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have e2 : Complex.exp (-(t : ℂ) / 2) * Complex.exp (t / 2) = 1 := by
    rw [← Complex.exp_add, show -(t : ℂ) / 2 + t / 2 = 0 by ring, Complex.exp_zero]
  have e3 : (2 : ℂ) ^ (v' - w) * (2 : ℂ) ^ (-(v' - w)) = 1 := by
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  linear_combination C * (Complex.exp (-(t : ℂ) / 2) * Complex.exp (t / 2)
      * ((2 : ℂ) ^ (v' - w) * 2 ^ (-(v' - w)))) * e1
    + C * ((2 : ℂ) ^ (v' - w) * 2 ^ (-(v' - w))) * e2 + C * e3

/-- The walk gives `G`. -/
theorem Gw_eq_walkSum (y : ℕ → ℤ) (t : ℝ) (m' : ℕ) (hy : ∀ a b, a ≤ b → b ≤ m' → y b ≤ y a)
    (v' : ℤ) : ∀ (n j : ℕ), n + j = m' + 1 → ∀ w : ℤ,
    Gw y t m' j w v' = -(-1) ^ (m' - j) * Real.exp (t / 2) * (2 : ℝ) ^ (w - v')
      * walkSum y (Bfun t m' v') n j w := by
  intro n
  induction n with
  | zero =>
    intro j hj w
    have : Icc j m' = ∅ := Icc_eq_empty (by omega)
    simp [Gw, this, walkSum]
  | succ n ih =>
    intro j hj w
    have hjm : j ≤ m' := by omega
    rw [walkSum]
    split_ifs with h
    · rw [Gw_of_lt y t m' hy hjm h]
      unfold Bfun
      have e1 := neg_one_pow_mul_self (m' - j)
      have e2 : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
        rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
      have e3 : (2 : ℝ) ^ (w - v') * (2 : ℝ) ^ (v' - w) = 1 := by
        rw [← zpow_add₀ two_ne_zero, show w - v' + (v' - w) = 0 by ring, zpow_zero]
      set S := Sbar t (m' - j) w v'
      linear_combination S * (Real.exp (t / 2) * Real.exp (-t / 2)
          * ((2 : ℝ) ^ (w - v') * 2 ^ (v' - w))) * e1
        + S * ((2 : ℝ) ^ (w - v') * 2 ^ (v' - w)) * e2 + S * e3
    · rw [Gw_of_le y t m' (not_lt.1 h)]
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun s => ?_
      rw [ih (j + 1) (by omega)]
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · have : n = 0 := by omega
        subst this
        simp [walkSum]
      have e1 : m' - j = (m' - (j + 1)) + 1 := by omega
      have e2 : (2 : ℝ) ^ (w - 1 - (s : ℤ) - v') = (2 : ℝ) ^ (w - v') * (1 / 2) ^ (s + 1) := by
        have : w - 1 - (s : ℤ) - v' = (w - v') - ((s + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [this, zpow_sub₀ two_ne_zero, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
      rw [e1, e2, pow_succ]
      ring

theorem qb_neg (j d : ℕ) : qb j (-((d + 1 : ℕ) : ℤ)) = (-1) ^ j * (d.choose j : ℝ) := by
  have h1 : ∀ d : ℕ, qb j (-((d + 1 : ℕ) : ℤ))
      = ∏ i ∈ range j, (-1) * (((d : ℝ) - i) / (i + 1)) := by
    intro d
    unfold qb
    refine prod_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h1, prod_mul_distrib, prod_const, card_range]
  congr 1
  rw [prod_div_distrib]
  have h2 : ∏ i ∈ range j, ((i : ℝ) + 1) = (j.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
    exact prod_congr rfl fun i _ => by push_cast; ring
  have h3 : ∏ i ∈ range j, ((d : ℝ) - i) = (d.descFactorial j : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    by_cases h : j ≤ d
    · refine prod_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [Nat.cast_sub (by omega)]
    · have hd : d ∈ range j := mem_range.2 (by omega)
      rw [prod_eq_zero hd (sub_self _), prod_eq_zero (i := d) hd]
      rw [Nat.sub_self, Nat.cast_zero]
  rw [h2, h3, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀]
  exact_mod_cast j.factorial_ne_zero

variable {n : ℕ}

/-- The conjugated kernel. -/
noncomputable def Kt (y : Fin (n + 1) → ℤ) (t : ℝ) (a : ℕ → ℕ) (p q : Pts a (n + 1)) : ℝ :=
  (∑' w : ℤ, Afun t p.1 (y (Fin.last n) + (p.2 : ℕ) - w)
      * walkSum (yNat y) (Bfun t q.1 (y (Fin.last n) + (q.2 : ℕ))) ((q.1 : ℕ) + 1) 0 w)
    - (if (p.1 : ℕ) < q.1 ∧ (q.2 : ℕ) < p.2 then
        (((p.2 : ℕ) - q.2 - 1).choose ((q.1 : ℕ) - p.1 - 1) : ℝ) * (1 / 2) ^ ((p.2 : ℕ) - (q.2 : ℕ))
      else 0)

variable (y : Fin (n + 1) → ℤ) (t : ℝ) (a : ℕ → ℕ)

/-- The conjugating factor. -/
noncomputable def conjFactor (p : Pts a (n + 1)) : ℝ :=
  (-1) ^ (p.1 : ℕ) * (2 : ℝ) ^ (y (Fin.last n) + (p.2 : ℕ))

theorem conjFactor_ne_zero (p : Pts a (n + 1)) : conjFactor y a p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (zpow_ne_zero _ two_ne_zero)

theorem Kfin_eq_conj (hy : StrictAnti y) (p q : Pts a (n + 1)) :
    Kfin a (n + 1) (ftas y t) p q
      = conjFactor y a p * Kt y t a p q * (conjFactor y a q)⁻¹ := by
  set m : ℕ := (p.1 : ℕ) with hm
  set m' : ℕ := (q.1 : ℕ) with hm'
  set v : ℤ := y (Fin.last n) + (p.2 : ℕ) with hv
  set v' : ℤ := y (Fin.last n) + (q.2 : ℕ) with hv'
  have hc : conjFactor y a p * (conjFactor y a q)⁻¹ = (-1) ^ m * (-1) ^ m' * (2 : ℝ) ^ (v - v') := by
    unfold conjFactor
    try simp only [← hm, ← hm', ← hv, ← hv']
    rw [mul_inv, zpow_sub₀ two_ne_zero, div_eq_mul_inv]
    have : ((-1 : ℝ) ^ m')⁻¹ = (-1) ^ m' := by
      rw [← inv_pow, inv_neg_one]
    rw [this]
    ring
  rw [mul_right_comm, hc, Kfin_eq y t a hy]
  unfold Kt
  try simp only [← hm, ← hm', ← hv, ← hv']
  rw [mul_sub]
  have hanti : ∀ a b, a ≤ b → b ≤ m' → yNat y b ≤ yNat y a := fun _ _ h _ => yNat_antitone hy h
  have hmain : (∑' w : ℤ, F (-((m + 1 : ℕ) : ℤ)) t (v - w) * Gw (yNat y) t m' 0 w v')
      = (-1) ^ m * (-1) ^ m' * (2 : ℝ) ^ (v - v') * ∑' w : ℤ, Afun t m (v - w)
        * walkSum (yNat y) (Bfun t m' v') (m' + 1) 0 w := by
    rw [← tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [Gw_eq_walkSum (yNat y) t m' hanti v' (m' + 1) 0 (by omega), Nat.sub_zero, Afun]
    have e3 : (2 : ℝ) ^ (w - v') = (2 : ℝ) ^ (v - v') * (2 : ℝ) ^ (-(v - w)) := by
      rw [← zpow_add₀ two_ne_zero]
      congr 1
      ring
    rw [e3, pow_succ]
    set W := walkSum (yNat y) (Bfun t m' v') (m' + 1) 0 w
    set Fv := F (-((m + 1 : ℕ) : ℤ)) t (v - w)
    linear_combination (Fv * (-1) ^ m' * Real.exp (t / 2) * (2 : ℝ) ^ (v - v')
        * (2 : ℝ) ^ (-(v - w)) * W) * neg_one_pow_mul_self m
  rw [hmain, sub_eq_add_neg]
  congr 1
  by_cases h : m < m'
  swap
  · rw [if_neg h, if_neg (fun c => h c.1), mul_zero, neg_zero]
  by_cases h' : (q.2 : ℕ) < p.2
  swap
  · rw [if_pos h, if_neg h', if_neg (fun c => h' c.2), mul_zero, neg_zero]
  rw [if_pos h, if_pos h', if_pos ⟨h, h'⟩]
  set d : ℕ := (p.2 : ℕ) - q.2 with hd
  have e1 : ((q.2 : ℕ) - (p.2 : ℕ) : ℤ) = -(((d - 1) + 1 : ℕ) : ℤ) := by omega
  have e2 : v - v' = (d : ℤ) := by
    rw [hv, hv']
    omega
  rw [e1, qb_neg, ← sub_eq_add_neg v v', e2, zpow_natCast]
  have e3 : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  have e4 : (-1 : ℝ) ^ (m' - m - 1) = -((-1) ^ m * (-1) ^ m') := by
    have h1 : m' = (m' - m - 1) + 1 + m := by omega
    have h2 : (-1 : ℝ) ^ m' = -((-1) ^ (m' - m - 1) * (-1) ^ m) := by
      conv_lhs => rw [h1]
      rw [pow_add, pow_succ]
      ring
    rw [h2]
    linear_combination (-(-1 : ℝ) ^ (m' - m - 1)) * neg_one_pow_mul_self m
  rw [e4]
  linear_combination ((-1 : ℝ) ^ m * (-1) ^ m' * ((d - 1).choose (m' - m - 1) : ℝ)) * e3

/-- **The determinantal formula with the conjugated kernel.** -/
theorem det_one_sub_Kfin (hy : StrictAnti y) :
    (1 - Kfin a (n + 1) (ftas y t)).det = (1 - Matrix.of (Kt y t a)).det := by
  have h : 1 - Kfin a (n + 1) (ftas y t)
      = Matrix.diagonal (conjFactor y a) * (1 - Matrix.of (Kt y t a))
        * Matrix.diagonal (fun p => (conjFactor y a p)⁻¹) := by
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.of_apply, Kfin_eq_conj y t a hy, Matrix.one_apply]
    split_ifs with hpq
    · subst hpq
      have := conjFactor_ne_zero y a p
      field_simp
    · ring
  rw [h, det_mul, det_mul, det_diagonal, det_diagonal, prod_inv_distrib, mul_comm (∏ i, _),
    mul_assoc, mul_inv_cancel₀, mul_one]
  exact prod_ne_zero_iff.2 fun p _ => conjFactor_ne_zero y a p

end FiniteRangeExclusion.Tasep
