/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The bound for the exponent

The inequality at one point in the file `Weighted` needs

  `((n + 2) s)² < 4 (n + 1) ((4 n - 1) s + 4 n)`,

where `s + 2` is the exponent. For `0 < s` this follows from `s + 2 < rStar n` with the number
`rStar n` below (`sq_lt_of_lt_rStar`). For example `rStar 2 = (37 + 5 √33) / 8`, about `8.2`, and
`rStar 3 = 10`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-- The bound for the exponent `r` in the theorem on fixed points in `L ^ r`. It is not claimed that
this bound is the best one. -/
def rStar (n : ℕ) : ℝ :=
  2 + 2 * ((4 * n - 1) * (n + 1) + (2 * n + 1) * √((n + 1) * (5 * n + 1))) / (n + 2) ^ 2

theorem sq_lt_of_lt {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s)
    (h : s + 2 <
      2 + 2 * ((4 * x - 1) * (x + 1) + (2 * x + 1) * √((x + 1) * (5 * x + 1))) / (x + 2) ^ 2) :
    ((x + 2) * s) ^ 2 < 4 * (x + 1) * ((4 * x - 1) * s + 4 * x) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hc : 0 < (x + 2) ^ 2 := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = √((x + 1) * (5 * x + 1)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Real.sqrt_nonneg _
  have ht2 : t ^ 2 = (x + 1) * (5 * x + 1) := by
    rw [ht]
    exact Real.sq_sqrt (by positivity)
  rw [← ht] at h
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * ((4 * x - 1) * (x + 1)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * ((2 * x + 1) * t) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  have hTd : T ^ 2 = d ^ 2 + 16 * x * (x + 1) * (x + 2) ^ 2 := by
    rw [hT, hd]
    linear_combination 4 * (2 * x + 1) ^ 2 * ht2
  have h1 : (x + 2) ^ 2 * s < d + T := by
    have h2 : s < 2 * ((4 * x - 1) * (x + 1) + (2 * x + 1) * t) / (x + 2) ^ 2 := by linarith
    have h3 := (lt_div_iff₀ hc).1 h2
    rw [hd, hT]
    linarith
  have h2 : d < T := by
    refine lt_of_pow_lt_pow_left₀ 2 hT0 ?_
    have h3 : 0 < 16 * x * (x + 1) * (x + 2) ^ 2 := by positivity
    linarith
  have h3 : ((x + 2) ^ 2 * s - d) ^ 2 < T ^ 2 :=
    sq_lt_sq' (by linarith [mul_pos hc hs]) (by linarith)
  have e : (x + 2) ^ 2 * (((x + 2) * s) ^ 2 - 4 * (x + 1) * ((4 * x - 1) * s + 4 * x)) =
      ((x + 2) ^ 2 * s - d) ^ 2 - T ^ 2 := by
    rw [hTd, hd]
    ring
  by_contra h4
  have h5 := mul_nonneg hc.le (sub_nonneg.2 (not_lt.1 h4))
  rw [e] at h5
  linarith

theorem sq_lt_of_lt_rStar {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (h : s + 2 < rStar n) :
    ((n + 2) * s) ^ 2 < 4 * (n + 1) * ((4 * n - 1) * s + 4 * n) :=
  sq_lt_of_lt (by exact_mod_cast one_le_two.trans hn) hs h

theorem rStar_two : rStar 2 = (37 + 5 * √33) / 8 := by
  have e : (((2 : ℕ) : ℝ) + 1) * (5 * ((2 : ℕ) : ℝ) + 1) = 33 := by norm_num
  rw [rStar, e]
  push_cast
  ring

theorem rStar_three : rStar 3 = 10 := by
  have e : (((3 : ℕ) : ℝ) + 1) * (5 * ((3 : ℕ) : ℝ) + 1) = 8 ^ 2 := by norm_num
  rw [rStar, e, Real.sqrt_sq (by norm_num)]
  norm_num

end HyperbolicLatticeCouplings.Lib.Taut.Lr
