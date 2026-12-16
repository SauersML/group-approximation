/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Perfect.Weight
public import Mathlib

/-!
# If no change of the weights helps, then the central element is a scalar

Let `C` be a unitary matrix with normalised trace `z`.  Give the basis vectors weights that depend on the eigenvalues of
the real part of `C`, or of the imaginary part: larger weights for larger eigenvalues (`hgt κ L true`), or the opposite (`hgt κ L false`).
The two weights add up to a constant, so `z` lies between the two weighted traces.  If neither of them is further from
`1` than `z`, up to a small error, then both are close to `z`, because the square of the distance is strictly convex.

* `combine`: strict convexity;
* `vary`: so the real part of `C`, as well as the imaginary part, does not correlate with `C`;
* `scalar_of_vary`: and then `C` is close to `z • 1`.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

open Matrix Lamps
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Strict convexity -/

/-- If two parts are not further from `0` than their average, then they are close to the average. -/
theorem combine {A B w : ℂ} {k k' ε : ℝ} (hk : 0 < k) (hk' : 0 < k') (h : A + B = ((k + k' : ℝ) : ℂ) * w)
    (hA : ‖A‖ ^ 2 ≤ k ^ 2 * (‖w‖ ^ 2 + ε)) (hB : ‖B‖ ^ 2 ≤ k' ^ 2 * (‖w‖ ^ 2 + ε)) :
    ‖A - (k : ℂ) * w‖ ^ 2 ≤ k * k' * ε := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hr hi
  have hb1 : B.re = (k + k') * w.re - A.re := by linarith
  have hb2 : B.im = (k + k') * w.im - A.im := by linarith
  simp only [Complex.sq_norm, Complex.normSq_apply] at hA hB ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [hb1, hb2] at hB
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hA hk'.le) (mul_le_mul_of_nonneg_left hB hk.le)
  refine le_of_mul_le_mul_left ?_ (add_pos hk hk')
  nlinarith [h1]

/-! ### The weights -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The weights: about `L * (1 + κ a / 2)`, or what is missing to `2 * L`. -/
def hgt (κ : n → ℝ) (L : ℕ) (b : Bool) (a : n) : ℕ :=
  if b = true then ⌊(L : ℝ) * (1 + κ a / 2)⌋₊ else 2 * L - ⌊(L : ℝ) * (1 + κ a / 2)⌋₊

section weights

variable {κ : n → ℝ} (hκ : ∀ a, |κ a| ≤ 1) (L : ℕ)

include hκ

theorem hgt_true (a : n) : (hgt κ L true a : ℝ) ≤ L * (1 + κ a / 2) ∧ L * (1 + κ a / 2) - 1 ≤ hgt κ L true a := by
  have h1 := abs_le.1 (hκ a)
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : (0 : ℝ) ≤ L * (1 + κ a / 2) := mul_nonneg hL (by linarith [h1.1])
  have h3 : hgt κ L true a = ⌊(L : ℝ) * (1 + κ a / 2)⌋₊ := ite_eq_left rfl
  rw [h3]
  exact ⟨Nat.floor_le h2, by linarith [Nat.lt_floor_add_one ((L : ℝ) * (1 + κ a / 2))]⟩

theorem hgt_true_le (a : n) : hgt κ L true a ≤ 2 * L := by
  have h1 := abs_le.1 (hκ a)
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : (hgt κ L true a : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [(hgt_true hκ L a).1, h1.2]
  exact_mod_cast h2

theorem hgt_false (a : n) : (hgt κ L false a : ℝ) = 2 * L - hgt κ L true a := by
  have h1 : hgt κ L false a = 2 * L - hgt κ L true a := by
    have h2 : hgt κ L true a = ⌊(L : ℝ) * (1 + κ a / 2)⌋₊ := ite_eq_left rfl
    rw [h2]
    exact ite_eq_right Bool.false_ne_true
  rw [h1, Nat.cast_sub (hgt_true_le hκ L a), Nat.cast_mul, Nat.cast_ofNat]

theorem hgt_le (b : Bool) (a : n) : hgt κ L b a ≤ 2 * L := by
  cases b
  · exact (ite_eq_right Bool.false_ne_true : hgt κ L false a = _).trans_le (Nat.sub_le _ _)
  · exact hgt_true_le hκ L a

/-- No weight is small. -/
theorem le_hgt (hL : 4 ≤ L) (b : Bool) (a : n) : (L : ℝ) / 4 ≤ hgt κ L b a := by
  have h1 := abs_le.1 (hκ a)
  have h2 := hgt_true hκ L a
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  cases b
  · rw [hgt_false hκ]
    nlinarith [h1.2, h2.1]
  · nlinarith [h1.1, h2.2]

/-- The weights depend slowly on the eigenvalues. -/
theorem hgt_sub_le (b : Bool) (a a' : n) : |(hgt κ L b a : ℝ) - hgt κ L b a'| ≤ L * |κ a - κ a'| + 1 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : |(hgt κ L true a : ℝ) - hgt κ L true a'| ≤ L * |κ a - κ a'| + 1 := by
    have h1 := hgt_true hκ L a
    have h2 := hgt_true hκ L a'
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self (κ a - κ a')) hL
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (κ a - κ a')) hL
    have h5 := mul_nonneg hL (abs_nonneg (κ a - κ a'))
    rw [abs_le]
    constructor
    · nlinarith [h1.2, h2.1]
    · nlinarith [h1.1, h2.2]
  cases b
  · rw [hgt_false hκ, hgt_false hκ]
    have e : (2 * L - hgt κ L true a : ℝ) - (2 * L - hgt κ L true a')
        = -((hgt κ L true a : ℝ) - hgt κ L true a') := by ring
    rw [e, abs_neg]
    exact key
  · exact key

/-- **No change of the weights helps, so there is no correlation.** -/
theorem vary {E : n → ℂ} (hE : ∀ a, ‖E a‖ ≤ 1) {z : ℂ} (hz : ∑ a, E a = Fintype.card n * z)
    (hn : 0 < Fintype.card n) (hL : 4 ≤ L) {ε : ℝ}
    (h : ∀ b : Bool, ‖∑ a, (hgt κ L b a : ℂ) * (E a - 1)‖ ^ 2
      ≤ (∑ a, (hgt κ L b a : ℝ)) ^ 2 * (‖z - 1‖ ^ 2 + ε)) :
    ‖∑ a, (κ a : ℂ) * (E a - z)‖ ≤ Fintype.card n * (2 * √ε + 4 / L) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card n := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact Nat.cast_pos.2 hn
  have hNc : ((Fintype.card n : ℕ) : ℂ) = ((N : ℝ) : ℂ) := by rw [hN, Complex.ofReal_natCast]
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  haveI : Nonempty n := Fintype.card_pos_iff.1 hn
  have hpos : ∀ b, 0 < ∑ a, (hgt κ L b a : ℝ) := fun b =>
    Finset.sum_pos (fun a _ => lt_of_lt_of_le (by linarith) (le_hgt hκ L hL b a)) Finset.univ_nonempty
  obtain ⟨k, hk⟩ : ∃ k, k = ∑ a, (hgt κ L true a : ℝ) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = ∑ a, (hgt κ L false a : ℝ) := ⟨_, rfl⟩
  have hkk : k + k' = 2 * L * N := by
    rw [hk, hk', ← Finset.sum_add_distrib]
    simp only [hgt_false hκ, add_sub_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hN]
    ring
  have hk0 : 0 < k := by rw [hk]; exact hpos true
  have hk0' : 0 < k' := by rw [hk']; exact hpos false
  have hzn : ‖z‖ ≤ 1 := by
    have h1 : ‖∑ a, E a‖ ≤ N := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hE a).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hN]
    rw [hz, hNc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0] at h1
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact h1) hN0
  have hsum : ∑ a, (E a - z) = 0 := by
    rw [Finset.sum_sub_distrib, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self]
  -- both weighted traces are close to `z`
  have h1 : ∑ a, (hgt κ L true a : ℂ) * (E a - 1) + ∑ a, (hgt κ L false a : ℂ) * (E a - 1)
      = ((k + k' : ℝ) : ℂ) * (z - 1) := by
    have h2 : ∀ a, (hgt κ L true a : ℂ) * (E a - 1) + (hgt κ L false a : ℂ) * (E a - 1)
        = ((2 * L : ℝ) : ℂ) * (E a - 1) := fun a => by
      have h3 : ((hgt κ L false a : ℕ) : ℂ) = ((2 * L : ℝ) : ℂ) - (hgt κ L true a : ℂ) := by
        rw [← Complex.ofReal_natCast, hgt_false hκ, Complex.ofReal_sub, Complex.ofReal_natCast]
      rw [h3]
      ring
    rw [← Finset.sum_add_distrib]
    simp only [h2]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hkk, hNc,
      Complex.ofReal_mul (2 * L)]
    ring
  have h2 := combine hk0 hk0' h1 (by rw [hk]; exact h true) (by rw [hk']; exact h false)
  have h3 : ∑ a, (hgt κ L true a : ℂ) * (E a - 1) - (k : ℂ) * (z - 1) = ∑ a, (hgt κ L true a : ℂ) * (E a - z) := by
    have h4 : (k : ℂ) = ∑ a, (hgt κ L true a : ℂ) := by
      rw [hk, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ => Complex.ofReal_natCast _
    rw [h4, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h3] at h2
  have hε : 0 ≤ ε := by
    by_contra hlt
    have h4 := mul_neg_of_pos_of_neg (mul_pos hk0 hk0') (not_le.1 hlt)
    linarith [sq_nonneg ‖∑ a, (hgt κ L true a : ℂ) * (E a - z)‖]
  have h4 : ‖∑ a, (hgt κ L true a : ℂ) * (E a - z)‖ ≤ L * N * √ε := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2.trans ?_)
    rw [mul_pow, Real.sq_sqrt hε]
    refine mul_le_mul_of_nonneg_right ?_ hε
    have h5 : (L * N) ^ 2 = ((k + k') / 2) ^ 2 := by rw [hkk]; ring
    rw [h5]
    nlinarith [sq_nonneg (k - k')]
  -- subtract the constant part and the rounding
  obtain ⟨e, he⟩ : ∃ e : n → ℝ, e = fun a => (hgt κ L true a : ℝ) - L * (1 + κ a / 2) := ⟨_, rfl⟩
  have he1 : ∀ a, |e a| ≤ 1 := fun a => by
    have h5 := hgt_true hκ L a
    rw [he, abs_le]
    constructor
    · show -1 ≤ (hgt κ L true a : ℝ) - L * (1 + κ a / 2)
      linarith [h5.2]
    · show (hgt κ L true a : ℝ) - L * (1 + κ a / 2) ≤ 1
      linarith [h5.1]
  have h5 : ∑ a, (hgt κ L true a : ℂ) * (E a - z)
      = ((L / 2 : ℝ) : ℂ) * ∑ a, (κ a : ℂ) * (E a - z) + ∑ a, (e a : ℂ) * (E a - z) := by
    have h6 : ∀ a, (hgt κ L true a : ℂ) * (E a - z) = ((L : ℝ) : ℂ) * (E a - z)
        + (((L / 2 : ℝ) : ℂ) * ((κ a : ℂ) * (E a - z)) + (e a : ℂ) * (E a - z)) := fun a => by
      have h7 : (hgt κ L true a : ℂ) = ((L * (1 + κ a / 2) + e a : ℝ) : ℂ) := by
        rw [he, ← Complex.ofReal_natCast]
        congr 1
        show (hgt κ L true a : ℝ) = L * (1 + κ a / 2) + ((hgt κ L true a : ℝ) - L * (1 + κ a / 2))
        ring
      rw [h7]
      push_cast
      ring
    simp only [h6]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero, zero_add]
  have h6 : ‖∑ a, (e a : ℂ) * (E a - z)‖ ≤ 2 * N := by
    refine (norm_sum_le _ _).trans ?_
    have h7 : ∀ a, ‖(e a : ℂ) * (E a - z)‖ ≤ 2 := fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h8 : ‖E a - z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hE a])
      calc |e a| * ‖E a - z‖ ≤ 1 * 2 := mul_le_mul (he1 a) h8 (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    refine (Finset.sum_le_sum fun a _ => h7 a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    ring
  have h7 : L / 2 * ‖∑ a, (κ a : ℂ) * (E a - z)‖ ≤ L * N * √ε + 2 * N := by
    have h8 : ((L / 2 : ℝ) : ℂ) * ∑ a, (κ a : ℂ) * (E a - z)
        = ∑ a, (hgt κ L true a : ℂ) * (E a - z) - ∑ a, (e a : ℂ) * (E a - z) := by rw [h5]; ring
    have h9 := norm_sub_le (∑ a, (hgt κ L true a : ℂ) * (E a - z)) (∑ a, (e a : ℂ) * (E a - z))
    rw [← h8, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hL0)] at h9
    linarith
  rw [← hN]
  refine le_of_mul_le_mul_left (h7.trans_eq ?_) (half_pos hL0)
  field_simp
  ring

end weights

/-! ### Real and imaginary part -/

/-- The real part of `ζ • C`. -/
def part (ζ : ℂ) (C : Matrix n n ℂ) : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (ζ • C + star ζ • Cᴴ)

theorem part_herm (ζ : ℂ) (C : Matrix n n ℂ) : (part ζ C).IsHermitian := by
  rw [IsHermitian, part, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_conjTranspose, star_star, Complex.star_def, Complex.conj_ofReal, add_comm]

/-- **No correlation, so a scalar.** -/
theorem scalar_of_vary (C : unitaryGroup n ℂ) {z : ℂ} {θ : ℝ}
    (hz : trace (C : Matrix n n ℂ) = Fintype.card n * z)
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖trace (part ζ (C : Matrix n n ℂ) * (C : Matrix n n ℂ))
      - z * trace (part ζ (C : Matrix n n ℂ))‖ ≤ Fintype.card n * θ) :
    fsq ((C : Matrix n n ℂ) - z • 1) ≤ 2 * θ * Fintype.card n := by
  have h1 := h 1 norm_one
  have h2 := h (-Complex.I) (by rw [norm_neg, Complex.norm_I])
  obtain ⟨X, hX⟩ : ∃ X, X = part 1 (C : Matrix n n ℂ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = part (-Complex.I) (C : Matrix n n ℂ) := ⟨_, rfl⟩
  rw [← hX] at h1
  rw [← hY] at h2
  have e : (C : Matrix n n ℂ)ᴴ = X - Complex.I • Y := by
    rw [hX, hY]
    ext i j
    simp only [part, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_neg, star_one,
      Complex.star_def, Complex.conj_I, neg_neg]
    have hI := Complex.I_mul_I
    push_cast
    linear_combination (-(1 / 2 : ℂ) * (C : Matrix n n ℂ) i j + (1 / 2 : ℂ) * (C : Matrix n n ℂ)ᴴ i j) * hI
  -- the trace of `C* C`
  have t1 : trace ((C : Matrix n n ℂ)ᴴ * (C : Matrix n n ℂ)) = Fintype.card n := by
    rw [unit_left, trace_one]
  have t2 : trace ((C : Matrix n n ℂ)ᴴ) = Fintype.card n * star z := by
    rw [trace_conjTranspose, hz, star_mul', star_natCast]
  have t3 : (Fintype.card n : ℂ) - z * (Fintype.card n * star z)
      = (trace (X * (C : Matrix n n ℂ)) - z * trace X)
        - Complex.I * (trace (Y * (C : Matrix n n ℂ)) - z * trace Y) := by
    rw [← t2, ← t1, e, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_sub, trace_smul, trace_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have t4 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have t5 : (Fintype.card n : ℂ) - z * (Fintype.card n * star z)
      = ((Fintype.card n * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
    have t6 : (Fintype.card n : ℂ) - z * (Fintype.card n * star z) = Fintype.card n * (1 - z * star z) := by ring
    rw [t6, t4]
    push_cast
    ring
  have h3 : (Fintype.card n : ℝ) * (1 - ‖z‖ ^ 2) ≤ 2 * θ * Fintype.card n := by
    have h4 := norm_sub_le (trace (X * (C : Matrix n n ℂ)) - z * trace X)
      (Complex.I * (trace (Y * (C : Matrix n n ℂ)) - z * trace Y))
    rw [← t3, t5, norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h4
    have h5 := le_abs_self ((Fintype.card n : ℝ) * (1 - ‖z‖ ^ 2))
    rw [← Real.norm_eq_abs] at h5
    linarith
  -- the distance to the scalar
  have h4 : ip (C : Matrix n n ℂ) (z • 1) = Fintype.card n * ‖z‖ ^ 2 := by
    have h5 : trace ((C : Matrix n n ℂ)ᴴ * (z • (1 : Matrix n n ℂ))) = ((Fintype.card n * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, t2, smul_eq_mul]
      have t6 : z * (Fintype.card n * star z) = Fintype.card n * (z * star z) := by ring
      rw [t6, t4]
      push_cast
      ring
    rw [ip, h5, Complex.ofReal_re]
  rw [fsq_sub, h4, fsq_unitary, fsq_smul, fsq_id]
  linarith

end

end LocallyIndicableNonsofic.Perfect
