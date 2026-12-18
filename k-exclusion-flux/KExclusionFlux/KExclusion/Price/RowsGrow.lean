/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.FlatLaw
public import KExclusionFlux.KExclusion.Price.Grows
public import KExclusionFlux.KExclusion.Price.RoughRows

/-!
# If the variance grows with the distance, the rows are rough

`VarianceGrows.roughRows`: between the distances `L ^ e` and `L` there are about `L ^ (1 - e)` steps
of the length `m`, and each of them adds `L ^ (-e)` to the variance.  So the variance for the
distance `L` is at least about `L ^ (1 - 2 * e)`.  By the law of the least prices to a flat end this
is the variance of a difference of two heights.  The slope of the heights is `p` if the prices are
those for `K - p`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

/-- Steps of the length `m` add up. -/
theorem add_steps_le {S : ℕ → ℝ} {X g : ℝ} {m L : ℕ}
    (h : ∀ l : ℕ, X ≤ l → l + m ≤ L → S l + g ≤ S (l + m)) (j : ℕ) :
    ∀ l : ℕ, X ≤ l → l + j * m ≤ L → S l + j * g ≤ S (l + j * m) := by
  induction j with
  | zero =>
    intro l _ _
    rw [Nat.cast_zero, zero_mul, add_zero, Nat.zero_mul, Nat.add_zero]
  | succ j ih =>
    intro l hl hL
    have e : l + (j + 1) * m = l + j * m + m := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [e] at hL ⊢
    have h1 := ih l hl ((Nat.le_add_right _ m).trans hL)
    have h2 := h (l + j * m) (hl.trans (Nat.cast_le.2 (Nat.le_add_right l (j * m)))) hL
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

/-- **If the variance grows with the distance, the rows are rough.** -/
theorem VarianceGrows.roughRows {K p : ℝ} (hp : 0 ≤ p) (hpK : p ≤ K)
    (h : VarianceGrows K (K - p)) : RoughRows K p := by
  intro ε hε
  obtain ⟨e, he⟩ : ∃ e, e = min ε 1 / 4 := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact div_pos (lt_min hε one_pos) (by norm_num)
  have he1 : 4 * e ≤ ε := by
    rw [he]
    linarith [min_le_left ε 1]
  have he2 : 4 * e ≤ 1 := by
    rw [he]
    linarith [min_le_right ε 1]
  have hX : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he0).comp tendsto_natCast_atTop_atTop
  filter_upwards [h e he0, hX.eventually_ge_atTop 8, eventually_ge_atTop 1] with L hL hX8 hL1
  obtain ⟨m, hm1, hmX, hN⟩ := hL
  obtain ⟨X, hXL⟩ : ∃ X, X = (L : ℝ) ^ e := ⟨_, rfl⟩
  rw [← hXL] at hX8 hmX
  have hX0 : 0 < X := by linarith
  have hLR : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hX4 : X ^ 4 = (L : ℝ) ^ (4 * e) := by
    rw [hXL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  have hX4L : X ^ 4 ≤ L := by
    rw [hX4]
    exact (Real.rpow_le_rpow_of_exponent_le hLR he2).trans_eq (Real.rpow_one _)
  have hXinv : (L : ℝ) ^ (-e) = X⁻¹ := by rw [hXL, Real.rpow_neg hL0.le]
  have hpow : (L : ℝ) ^ (1 - ε) ≤ L / X ^ 4 := by
    have g1 : (L : ℝ) / X ^ 4 = (L : ℝ) ^ (1 - 4 * e) := by
      rw [hX4, Real.rpow_sub hL0, Real.rpow_one]
    rw [g1]
    exact Real.rpow_le_rpow_of_exponent_le hLR (by linarith)
  -- `X` is much smaller than `L`
  have hX3 : 512 * X ≤ L := by
    have g1 : (8 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX8 3
    have g2 : (8 : ℝ) ^ 3 * X ≤ X ^ 3 * X := mul_le_mul_of_nonneg_right g1 hX0.le
    have g3 : X ^ 3 * X = X ^ 4 := by ring
    linarith
  have hceil : ⌈X⌉₊ ≤ L := Nat.ceil_le.2 (by linarith)
  obtain ⟨j, hj⟩ : ∃ j, j = (L - ⌈X⌉₊) / m := ⟨_, rfl⟩
  have hj1 : j * m ≤ L - ⌈X⌉₊ := by
    rw [hj]
    exact Nat.div_mul_le_self _ m
  have hj2 : L - ⌈X⌉₊ < (j + 1) * m := by
    rw [hj]
    have g1 := Nat.div_add_mod (L - ⌈X⌉₊) m
    have g2 := Nat.mod_lt (L - ⌈X⌉₊) hm1
    rw [Nat.succ_mul, Nat.mul_comm]
    omega
  have hjX : (L : ℝ) - 2 * X - 1 ≤ j * X := by
    have g1 : ((L - ⌈X⌉₊ : ℕ) : ℝ) ≤ (((j + 1) * m : ℕ) : ℝ) := Nat.cast_le.2 hj2.le
    rw [Nat.cast_sub hceil, Nat.cast_mul, Nat.cast_succ] at g1
    have g2 := Nat.ceil_lt_add_one hX0.le
    have g3 : ((j : ℝ) + 1) * m ≤ (j + 1) * X := mul_le_mul_of_nonneg_left hmX (by positivity)
    linarith
  filter_upwards [hN] with N hN
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ l, S l =
      ∫ ω, (flat K (K - p) ω 0 N l - flat K (K - p) ω 0 N 0) ^ 2 ∂blockLaw := ⟨_, fun _ ↦ rfl⟩
  have hstep : ∀ l : ℕ, X ≤ l → l + m ≤ L → S l + X⁻¹ ≤ S (l + m) := by
    intro l hl hlL
    rw [hS, hS, ← hXinv]
    exact hN l (hXL.symm.le.trans hl) hlL
  have hsum := add_steps_le hstep j (L - j * m) (by
    have g1 : ⌈X⌉₊ ≤ L - j * m := by omega
    exact (Nat.le_ceil X).trans (Nat.cast_le.2 g1)) (by omega)
  have hback : L - j * m + j * m = L := by omega
  rw [hback] at hsum
  have h0 : 0 ≤ S (L - j * m) := by
    rw [hS]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hbig : (L : ℝ) ^ (1 - ε) < S L := by
    refine hpow.trans_lt (lt_of_lt_of_le ?_ (by linarith : (j : ℝ) * X⁻¹ ≤ S L))
    rw [div_lt_iff₀ (by positivity)]
    have g1 : (j : ℝ) * X⁻¹ * X ^ 4 = j * X * X ^ 2 := by
      have g2 : X⁻¹ * X = 1 := inv_mul_cancel₀ hX0.ne'
      calc (j : ℝ) * X⁻¹ * X ^ 4 = j * X * X ^ 2 * (X⁻¹ * X) := by ring
        _ = j * X * X ^ 2 := by rw [g2, mul_one]
    rw [g1]
    have g2 : (8 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX8 2
    have g3 : (L : ℝ) / 2 ≤ j * X := by linarith
    have g4 : (L : ℝ) / 2 * 8 ^ 2 ≤ j * X * X ^ 2 :=
      mul_le_mul g3 g2 (by norm_num) (by linarith)
    linarith
  -- the law of the heights
  have hlaw := tendsto_semi_flat_sub (K := K) (p := K - p) (sub_nonneg.2 hpK) (sub_le_self K hp) N
    (L : ℤ) 0 (G := fun r ↦ r ^ 2) (measurable_id.pow_const 2) (C := 2) (c := 1) zero_le_one
    fun r ↦ by
      have g1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg r)
      have g2 := abs_nonneg r
      rw [abs_of_nonneg (sq_nonneg r), one_mul, ← sq_abs]
      linarith
  rw [sub_sub_cancel] at hlaw
  have hev := hlaw.eventually (lt_mem_nhds (by
    rw [hS] at hbig
    exact hbig))
  filter_upwards [hev] with n hn
  rw [Int.cast_natCast, Int.cast_zero, sub_zero] at hn
  exact hn.le

end KExclusionFlux.KExclusion.Price
