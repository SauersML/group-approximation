/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Det.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.LinearCombination

/-!
# The determinant inequality for barycentres: the eigenvalues

This file proves `EigenInequality`: for `N ≥ 3` positive numbers `l_j` with sum one and
`α ≥ 1 / (N - 1)`, the sum of `α log l_j - log (1 - l_j)` is largest exactly when all `l_j` are
equal.

The statement is due to G. Besson, G. Courtois and S. Gallot. The proof here uses neither
compactness nor critical points. Let `x` be the largest `l_j` and `m` the mean of the others. All
others are at most `x` and at most `1 - x`, and there `log y / (N - 1) - log (1 - y)` lies below
its tangent at `m` (`tangent_aux`). So the others may be replaced by `m`. What remains is
Bernoulli's inequality `z ≤ (1 + (z - 1) / M ^ 2) ^ (M ^ 2)` for `M = N - 1` and `z = N x`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

universe u

/-- `log a - log b` is at most `(a / b - b / a) / 2` for `0 < b ≤ a`. -/
theorem log_sub_log_le_of_ge {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    Real.log a - Real.log b ≤ (a / b - b / a) / 2 := by
  have ha : 0 < a := lt_of_lt_of_le hb h
  have h1 : 1 ≤ a / b := (one_le_div hb).2 h
  have h2 := Real.self_le_sinh_iff.2 (Real.log_nonneg h1)
  rw [Real.sinh_log (div_pos ha hb), inv_div, Real.log_div ha.ne' hb.ne'] at h2
  exact h2

/-- `log a - log b` is at most `2 (a - b) / (a + b)` for `0 < a ≤ b`. -/
theorem log_sub_log_le_of_le {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    Real.log a - Real.log b ≤ 2 * (a - b) / (a + b) := by
  have hb : 0 < b := lt_of_lt_of_le ha h
  have h1 : 1 ≤ b / a := (one_le_div ha).2 h
  have h2 := Real.le_log_one_add_of_nonneg (x := b / a - 1) (by linarith)
  have hw : b / a * a = b := div_mul_cancel₀ b ha.ne'
  have hd : 0 < b / a - 1 + 2 := by linarith
  have hs : 0 < a + b := by linarith
  have e1 : 1 + (b / a - 1) = b / a := by ring
  have e2 : 2 * (b / a - 1) / (b / a - 1 + 2) = -(2 * (a - b) / (a + b)) := by
    rw [← neg_div, div_eq_div_iff hd.ne' hs.ne']
    linear_combination 4 * hw
  rw [e1, e2, Real.log_div hb.ne' ha.ne'] at h2
  linarith

/-- The function `log y / M - log (1 - y)` lies below its tangent at `m`, as long as `y` and `m`
are not too large. Here `p = 1 - m` and `q = 1 - y`. -/
theorem tangent_aux {M m y p q : ℝ} (hM : 0 < M) (hm : 0 < m) (hy : 0 < y) (hp : 0 < p)
    (hq : 0 < q) (e : p - q = y - m) (h1 : M * m * y ≤ q * p)
    (h2 : M * m * (y + m) ≤ p * (p + q)) :
    Real.log y / M - Real.log q ≤
      Real.log m / M - Real.log p + (1 / (M * m) * (y - m) + 1 / p * (p - q)) := by
  have g : (Real.log y - Real.log m) / M = Real.log y / M - Real.log m / M := sub_div _ _ _
  rcases le_total m y with h | h
  · have a1 := (div_le_div_iff_of_pos_right hM).2 (log_sub_log_le_of_ge hm h)
    have a2 := log_sub_log_le_of_ge hq (show q ≤ p by linarith)
    have c := one_div_le_one_div_of_le (show 0 < M * m * y by positivity) h1
    have d := mul_le_mul_of_nonneg_left c (show 0 ≤ (y - m) ^ 2 / 2 by positivity)
    have i1 : 1 / (M * m) * (y - m) - (y / m - m / y) / 2 / M =
        (y - m) ^ 2 / 2 * (1 / (M * m * y)) := by field
    have i2 : 1 / p * (p - q) - (p / q - q / p) / 2 =
        -((p - q) ^ 2 / 2 * (1 / (q * p))) := by field
    have e' : (p - q) ^ 2 = (y - m) ^ 2 := by rw [e]
    rw [e'] at i2
    linarith
  · have a1 := (div_le_div_iff_of_pos_right hM).2 (log_sub_log_le_of_le hy h)
    have a2 := log_sub_log_le_of_le hp (show p ≤ q by linarith)
    have c := one_div_le_one_div_of_le (show 0 < M * m * (y + m) by positivity) h2
    have d := mul_le_mul_of_nonneg_left c (show 0 ≤ (y - m) ^ 2 by positivity)
    have i1 : 1 / (M * m) * (y - m) - 2 * (y - m) / (y + m) / M =
        (y - m) ^ 2 * (1 / (M * m * (y + m))) := by field
    have i2 : 1 / p * (p - q) - 2 * (p - q) / (p + q) =
        -((p - q) ^ 2 * (1 / (p * (p + q)))) := by field
    have e' : (p - q) ^ 2 = (y - m) ^ 2 := by rw [e]
    rw [e'] at i2
    linarith

/-- Bernoulli's inequality for the exponent `M ^ 2`, after taking logarithms. -/
theorem log_lt_of_ne_one {M z : ℝ} (hM : 1 < M) (hz : 0 < z) (h1 : z ≠ 1) :
    Real.log z < M ^ 2 * Real.log (1 + (z - 1) / M ^ 2) := by
  have hM2 : 1 < M ^ 2 := one_lt_pow₀ hM two_ne_zero
  have hM0 : 0 < M ^ 2 := by linarith
  have hs : -1 < (z - 1) / M ^ 2 := by
    rw [lt_div_iff₀ hM0]
    linarith
  have h := one_add_mul_self_lt_rpow_one_add hs.le
    (div_ne_zero (sub_ne_zero.2 h1) hM0.ne') hM2
  have e : 1 + M ^ 2 * ((z - 1) / M ^ 2) = z := by
    rw [mul_div_cancel₀ _ hM0.ne']
    ring
  rw [e] at h
  have h' := Real.log_lt_log hz h
  rwa [Real.log_rpow (by linarith)] at h'

/-- The algebra behind the last step: `N = M + 1`, and the letters stand for logarithms. -/
theorem base_algebra {M a b c d e : ℝ} (hM : 0 < M) :
    (M + 1) * (-a / M - (c - a)) - (b / M - e + M * ((e - c) / M - d)) =
      (M ^ 2 * (a + d - c) - (a + b)) / M := by
  field

/-- The sum of `log l_j / (N - 1) - log (1 - l_j)` is at most its value for equal numbers, and it
is smaller if the largest `l_i` is not `1 / N`. -/
theorem base_sum {n : Type u} [Fintype n] (l : n → ℝ) (N : ℝ) (hN : (Fintype.card n : ℝ) = N)
    (h3 : 3 ≤ Fintype.card n) (hl : ∀ j, 0 < l j) (h1 : ∑ j, l j = 1) :
    ∃ i, (∀ j, l j ≤ l i) ∧
      ∑ j, (Real.log (l j) / (N - 1) - Real.log (1 - l j)) ≤
        N * (Real.log (1 / N) / (N - 1) - Real.log (1 - 1 / N)) ∧
      (l i ≠ 1 / N → ∑ j, (Real.log (l j) / (N - 1) - Real.log (1 - l j)) <
        N * (Real.log (1 / N) / (N - 1) - Real.log (1 - 1 / N))) := by
  classical
  have hN3 : (3 : ℝ) ≤ N := by
    rw [← hN]
    exact_mod_cast h3
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = N - 1 := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := by linarith
  have hM : 0 < M := by linarith
  have hNM : N = M + 1 := by linarith
  have hne : (Finset.univ : Finset n).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ l hne
  have hi' : ∀ j, l j ≤ l i := fun j => hi j (Finset.mem_univ j)
  refine ⟨i, hi', ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = l i := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact hl i
  have hcardN : (((Finset.univ : Finset n).erase i).card : ℕ) + 1 = Fintype.card n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hcard : (((Finset.univ : Finset n).erase i).card : ℝ) = M := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hcardN
    rw [hN, Nat.cast_add, Nat.cast_one] at h
    linarith
  have hrest : ∑ j ∈ Finset.univ.erase i, l j = 1 - x := by
    have h := Finset.add_sum_erase Finset.univ l (Finset.mem_univ i)
    rw [h1, ← hx] at h
    linarith
  have hne' : ((Finset.univ : Finset n).erase i).Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hx1 : 0 < 1 - x := by
    rw [← hrest]
    exact Finset.sum_pos (fun j _ => hl j) hne'
  have hxN : 1 ≤ N * x := by
    have h := Finset.sum_le_card_nsmul Finset.univ l x (fun j _ => by rw [hx]; exact hi' j)
    rwa [h1, Finset.card_univ, nsmul_eq_mul, hN] at h
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 - x) / M := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact div_pos hx1 hM
  have hMm : M * m = 1 - x := by
    rw [hm, mul_div_cancel₀ _ hM.ne']
  have hmx : m ≤ x := by
    rw [hm, div_le_iff₀ hM]
    rw [hNM] at hxN
    linarith
  have hm1 : m ≤ 1 - x := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M by linarith) hm0.le
    linarith
  have hp : 0 < 1 - m := by linarith
  -- each of the others lies below the tangent at `m`
  have key : ∀ j ∈ Finset.univ.erase i, Real.log (l j) / M - Real.log (1 - l j) ≤
      (Real.log m / M - Real.log (1 - m)) + (1 / (M * m) + 1 / (1 - m)) * (l j - m) := by
    intro j hj
    have hy : 0 < l j := hl j
    have hyx : l j ≤ x := by
      rw [hx]
      exact hi' j
    have hy1 : l j ≤ 1 - x := by
      rw [← hrest]
      exact Finset.single_le_sum (fun k _ => (hl k).le) hj
    have hq : 0 < 1 - l j := by linarith
    have b1 : M * m * l j ≤ (1 - l j) * (1 - m) := by
      rw [hMm]
      exact mul_le_mul (by linarith) (by linarith) hy.le hq.le
    have b2 : M * m * (l j + m) ≤ (1 - m) * ((1 - m) + (1 - l j)) := by
      rw [hMm]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) hp.le
    have t := tangent_aux hM hm0 hy hp hq (by ring) b1 b2
    have e : (1 / (M * m) + 1 / (1 - m)) * (l j - m) =
        1 / (M * m) * (l j - m) + 1 / (1 - m) * ((1 - m) - (1 - l j)) := by ring
    rw [e]
    exact t
  have hsum : ∑ j ∈ Finset.univ.erase i, (Real.log (l j) / M - Real.log (1 - l j)) ≤
      M * (Real.log m / M - Real.log (1 - m)) := by
    refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, hrest, hMm]
    ring
  have htot : ∑ j, (Real.log (l j) / M - Real.log (1 - l j)) ≤
      (Real.log x / M - Real.log (1 - x)) + M * (Real.log m / M - Real.log (1 - m)) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun j => Real.log (l j) / M - Real.log (1 - l j)) (Finset.mem_univ i)
    rw [← h, hx]
    exact add_le_add le_rfl hsum
  -- the logarithms of the numbers that occur
  have hN0 : 0 < N := by linarith
  have L1 : Real.log m = Real.log (1 - x) - Real.log M := by
    rw [hm, Real.log_div hx1.ne' hM.ne']
  have L2 : Real.log (1 / N) = -Real.log N := by
    rw [one_div, Real.log_inv]
  have L3 : Real.log (1 - 1 / N) = Real.log M - Real.log N := by
    rw [← Real.log_div hM.ne' hN0.ne']
    congr 1
    rw [hMdef, sub_div, div_self hN0.ne']
  have L4 : Real.log (N * x) = Real.log N + Real.log x := Real.log_mul hN0.ne' hx0.ne'
  have L5 : Real.log (1 + (N * x - 1) / M ^ 2) =
      Real.log N + Real.log (1 - m) - Real.log M := by
    rw [← Real.log_mul hN0.ne' hp.ne', ← Real.log_div (mul_pos hN0 hp).ne' hM.ne']
    congr 1
    rw [hm, hNM]
    field
  have alg := base_algebra (a := Real.log N) (b := Real.log x) (c := Real.log M)
    (d := Real.log (1 - m)) (e := Real.log (1 - x)) hM
  rw [← hMdef, L2, L3]
  rw [L1] at htot
  have hN' : N * (-Real.log N / M - (Real.log M - Real.log N)) =
      (M + 1) * (-Real.log N / M - (Real.log M - Real.log N)) := by rw [← hNM]
  rw [hN', ← hx]
  by_cases hz : N * x = 1
  · have hB : M ^ 2 * (Real.log N + Real.log (1 - m) - Real.log M) -
        (Real.log N + Real.log x) = 0 := by
      rw [← L5, ← L4, hz]
      simp
    rw [hB, zero_div] at alg
    refine ⟨by linarith, fun h => absurd ?_ h⟩
    rw [eq_div_iff hN0.ne', mul_comm]
    exact hz
  · have hB := log_lt_of_ne_one (show 1 < M by linarith) (mul_pos hN0 hx0) hz
    rw [L4, L5] at hB
    have hpos : 0 < (M ^ 2 * (Real.log N + Real.log (1 - m) - Real.log M) -
        (Real.log N + Real.log x)) / M := div_pos (by linarith) hM
    rw [← alg] at hpos
    exact ⟨by linarith, fun _ => by linarith⟩

/-- The sum of the logarithms of positive numbers with sum one is at most its value for equal
numbers. -/
theorem sum_log_le_card {n : Type u} [Fintype n] (l : n → ℝ) (N : ℝ)
    (hN : (Fintype.card n : ℝ) = N) (hN0 : 0 < N) (hl : ∀ j, 0 < l j) (h1 : ∑ j, l j = 1) :
    ∑ j, Real.log (l j) ≤ N * Real.log (1 / N) := by
  have h : ∀ j ∈ (Finset.univ : Finset n), Real.log (l j) ≤ N * l j - (1 + Real.log N) := by
    intro j _
    have h2 := Real.log_le_sub_one_of_pos (mul_pos hN0 (hl j))
    rw [Real.log_mul hN0.ne' (hl j).ne'] at h2
    linarith
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hN, one_div, Real.log_inv]
  ring

/-- **The inequality for the eigenvalues**, with its case of equality. -/
theorem eigenInequality : EigenInequality.{u} := by
  intro n _ α l h3 hα hl h1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card n : ℝ) = N := ⟨_, rfl⟩
  rw [hN] at hα ⊢
  have hN3 : (3 : ℝ) ≤ N := by
    rw [← hN]
    exact_mod_cast h3
  have hN0 : 0 < N := by linarith
  obtain ⟨i, hi, hle, hlt⟩ := base_sum l N hN h3 hl h1
  have hlog := mul_le_mul_of_nonneg_left (sum_log_le_card l N hN hN0 hl h1)
    (sub_nonneg.2 hα)
  have e1 : ∑ j, (α * Real.log (l j) - Real.log (1 - l j)) =
      (α - 1 / (N - 1)) * ∑ j, Real.log (l j) +
        ∑ j, (Real.log (l j) / (N - 1) - Real.log (1 - l j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : N * (α * Real.log (1 / N) - Real.log (1 - 1 / N)) =
      (α - 1 / (N - 1)) * (N * Real.log (1 / N)) +
        N * (Real.log (1 / N) / (N - 1) - Real.log (1 - 1 / N)) := by ring
  rw [e1, e2]
  refine ⟨add_le_add hlog hle, fun heq => ?_⟩
  have hmax : l i = 1 / N := by
    by_contra hne
    exact absurd heq (ne_of_lt (add_lt_add_of_le_of_lt hlog (hlt hne)))
  have hz : ∑ j, (1 / N - l j) = 0 := by
    rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN,
      mul_one_div_cancel hN0.ne', sub_self]
  have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ 1 / N - l j := by
    intro j _
    rw [← hmax]
    exact sub_nonneg.2 (hi j)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
  intro j
  have h := hall j (Finset.mem_univ j)
  linarith

end QuaternionicCayleyMERigidity.Lib.Taut.Det
