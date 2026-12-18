/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Ends
public import KExclusionFlux.KExclusion.Price.Heights
public import KExclusionFlux.KExclusion.Price.Least
public import KExclusionFlux.KExclusion.SpeedUpper
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bounds for the mean excess are nearly attained

Let `meanExcess K p n y` be the mean excess of the best way from the place `0` to the place `y` in
the time `n`, for the density `p`.  For every density `u` it is at least
`n * (speed K u - speed K p) + (u - p) * y`.  Here it is shown that for every `u` some place `y`
attains this up to a constant times `x ^ 31`, where `n = x ^ 60` (`exists_meanExcess_le_line`).  So
the mean excess has all properties in the list `MeanExcess` (`meanExcess_mem`).

*Proof.*  Take the straight start with the slope `u`.  The height at `0` is the least of the numbers
`(u - p) * z` plus the price from `z` to `0`.  Its mean is `lineMean K n u`, which is at most
`n * speed K u` plus a constant times `x ^ 31`.  Places `z` with `|z| > n ^ 2` hardly count, as the
steps to them are too dear.  This leaves about `n ^ 2` places.  Every one of these prices is close
to its mean, and all moments of the difference are known.  So one of the means is at most the mean
of the least one plus a constant times `x ^ 31` (`exists_mean_le`, with the moment of the order
120).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Nat Topology

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

variable {K p u d : ℝ}

/-- The mean excess of the best way from the place `0` to the place `y` in the time `n`. -/
noncomputable def meanExcess (K p : ℝ) (n : ℕ) (y : ℤ) : ℝ :=
  ∫ ω, excess (K - p) p (speed K p) ω 0 n 0 y ∂blockLaw

theorem meanExcess_eq (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (y : ℤ) :
    meanExcess K p n y =
      ∫ ω, price (K - p) p Set.univ ω 0 n 0 y ∂blockLaw - speed K p * n := by
  unfold meanExcess excess
  rw [integral_sub (integrable_price_univ hp hpK n 0 y) (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- All places are alike. -/
theorem integral_price_shift (a b : ℝ) (n : ℕ) (x y u : ℤ) :
    ∫ ω, price a b Set.univ ω 0 n (x + u) (y + u) ∂blockLaw =
      ∫ ω, price a b Set.univ ω 0 n x y ∂blockLaw := by
  have hm : Measurable (shift u 0) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + u, e.2 + 0)
  have h1 := integral_map (μ := blockLaw) hm.aemeasurable
    (measurable_price a b Set.univ 0 n x y).aestronglyMeasurable
  rw [map_shift] at h1
  rw [h1]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (price_shift a b Set.univ ω u 0 0 n x y).symm)

/-! ### Places far away hardly count -/

/-- For the straight start with the slope `u` one of the places up to `R` gives nearly the least
price. -/
theorem exists_near (hp : 0 ≤ p) (hpK : p ≤ K) (hd : 0 < d) (hu : d ≤ u) (huK : u ≤ K - d) {R : ℕ}
    (hR : 1 ≤ R) (ω : Blocks) (n : ℕ) : ∃ z ∈ Finset.Icc (-(R : ℤ)) R,
      u * (z : ℝ) + p * (0 - (z : ℝ)) + price (K - p) p Set.univ ω 0 n z 0 ≤
        heightAt K p (line u) ω n 0 + 1 +
          (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 / (d * R) := by
  have hA : Admissible K (line u) := admissible_line (hd.le.trans hu) (by linarith)
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hdR : 0 < d * R := mul_pos hd hR0
  obtain ⟨N, hN⟩ : ∃ N, N = price (K - p) p Set.univ ω 0 n 0 0 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact price_nonneg _ _ _ _ _ _ _ _
  have hl0 : line u 0 = 0 := by
    unfold line
    rw [Int.cast_zero, mul_zero]
  have h1 : heightAt K p (line u) ω n 0 ≤ N := by
    have h2 := heightAt_le hA hp hpK ω n 0 0
    rwa [hl0, sub_self, mul_zero, add_zero, zero_add, ← hN] at h2
  have h2 : 0 ≤ heightAt K p (line u) ω n 0 := by
    have h3 := le_heightAt hA hp hpK ω n 0
    rwa [hl0] at h3
  rw [← hN]
  have hq : 0 ≤ (N + 1) ^ 2 / (d * R) := div_nonneg (sq_nonneg _) hdR.le
  rcases le_or_gt (N + 1) (d * R) with h | h
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, line u z + p * (((0 : ℤ) : ℝ) - z) +
        price (K - p) p Set.univ ω 0 n z 0 < heightAt K p (line u) ω n 0 + 1 :=
      exists_lt_of_ciInf_lt (lt_add_one _)
    rw [Int.cast_zero] at hz
    have hz' : u * (z : ℝ) + p * (0 - (z : ℝ)) + price (K - p) p Set.univ ω 0 n z 0 <
        heightAt K p (line u) ω n 0 + 1 := hz
    have h3 := toll_le_price (sub_nonneg.2 hpK) hp (A := Set.univ)
      (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n z 0
    have h4 : d * |(z : ℝ)| ≤ u * (z : ℝ) + p * (0 - (z : ℝ)) +
        price (K - p) p Set.univ ω 0 n z 0 := by
      rcases le_total 0 (z : ℝ) with h5 | h5
      · have h6 : p * ((z : ℝ) - ((0 : ℤ) : ℝ)) ≤ toll (K - p) p z 0 := le_max_right _ _
        rw [Int.cast_zero] at h6
        have h7 := mul_le_mul_of_nonneg_right hu h5
        rw [abs_of_nonneg h5]
        linarith
      · have h6 : (K - p) * (((0 : ℤ) : ℝ) - (z : ℝ)) ≤ toll (K - p) p z 0 := le_max_left _ _
        rw [Int.cast_zero] at h6
        have h7 := mul_le_mul_of_nonneg_right huK (neg_nonneg.2 h5)
        rw [abs_of_nonpos h5]
        linarith
    have h5 : |(z : ℝ)| < R := by
      refine lt_of_mul_lt_mul_left ?_ hd.le
      linarith
    have h6 := abs_lt.1 h5
    have h7 : -(R : ℤ) < z := by exact_mod_cast h6.1
    have h8 : z < (R : ℤ) := by exact_mod_cast h6.2
    exact ⟨z, Finset.mem_Icc.2 ⟨h7.le, h8.le⟩, by linarith⟩
  · refine ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have h3 : N + 1 ≤ (N + 1) ^ 2 / (d * R) := by
      rw [le_div_iff₀ hdR, sq]
      exact mul_le_mul_of_nonneg_left h.le (by linarith)
    rw [Int.cast_zero, sub_self, mul_zero, mul_zero, add_zero, zero_add, ← hN]
    linarith

/-- The second moment of the price of the best way from `0` to `0`. -/
theorem HeightsArePrices.integral_sq_le (H : HeightsArePrices K p) (hp : 0 ≤ p) (hpK : p ≤ K)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2) blockLaw ∧
      ∫ ω, (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 ∂blockLaw ≤ 32 * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, price (K - p) p Set.univ ω 0 n 0 0 ∂blockLaw := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact integral_nonneg fun ω ↦ price_nonneg _ _ _ _ _ _ _ _
  have hm1 : m ≤ n := by
    have h1 := integral_price_le (sub_nonneg.2 hpK) hp 0 n 0 0
    rwa [toll_self, zero_add, ← hm] at h1
  have hi : Integrable (fun ω ↦ (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2) blockLaw := by
    refine (integrable_abs_price_sub_pow hp hpK n 0 0 (-1) 2).congr (ae_of_all _ fun ω ↦ ?_)
    change |price (K - p) p Set.univ ω 0 n 0 0 - -1| ^ 2 =
      (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2
    rw [sq_abs, sub_neg_eq_add]
  refine ⟨hi, ?_⟩
  have h2 := H.integral_abs_price_sub_pow_le hp hpK hn 0 0 2
  rw [← hm, Nat.factorial_two, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
  have hi2 := integrable_abs_price_sub_pow hp hpK n 0 0 m 2
  have h3 : ∫ ω, (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 ∂blockLaw ≤
      ∫ ω, (2 * |price (K - p) p Set.univ ω 0 n 0 0 - m| ^ 2 + 2 * (m + 1) ^ 2) ∂blockLaw := by
    refine integral_mono hi ((hi2.const_mul 2).add (integrable_const _)) fun ω ↦ ?_
    change (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 ≤
      2 * |price (K - p) p Set.univ ω 0 n 0 0 - m| ^ 2 + 2 * (m + 1) ^ 2
    rw [sq_abs]
    have h4 := sq_nonneg (price (K - p) p Set.univ ω 0 n 0 0 - m - (m + 1))
    linarith
  rw [integral_add (hi2.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h3
  have h4 : Real.exp 1 ≤ 11 / 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h5 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (Nat.cast_nonneg n) hn1
  have h6 : (m + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h7 : 2 * Real.exp 1 * ((2 : ℕ) : ℝ) * n ≤ 11 * n := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [Nat.cast_ofNat]
    linarith
  linarith

/-! ### One place is nearly right -/

theorem HeightsArePrices.exists_meanExcess_le (H : HeightsArePrices K p) (hp : 0 ≤ p)
    (hpK : p ≤ K) (hd : 0 < d) (hu : d ≤ u) (huK : u ≤ K - d) {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {lam : ℝ} (hl : 0 < lam) (k : ℕ) : ∃ y : ℤ, meanExcess K p n y ≤
      lineMean K n u - n * speed K p + (u - p) * y + (1 + 32 * (n : ℝ) ^ 2 / (d * R) + lam +
        (2 * (R : ℝ) + 1) * (2 * Real.exp 1 * ((k + 1)! : ℝ) * Real.sqrt n ^ (k + 1)) /
          lam ^ k) := by
  have hu0 : 0 ≤ u := hd.le.trans hu
  have huK' : u ≤ K := by linarith
  have hA := admissible_line hu0 huK'
  have hdR : 0 < d * R := mul_pos hd (Nat.cast_pos.2 hR)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Real.exp 1 * ((k + 1)! : ℝ) * Real.sqrt n ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = Finset.Icc (-(R : ℤ)) R := ⟨_, rfl⟩
  have hS1 : (S.card : ℝ) = 2 * R + 1 := by
    have h1 : S.card = 2 * R + 1 := by
      rw [hS, Int.card_Icc]
      omega
    rw [h1]
    push_cast
    ring
  -- the prices, and a number that is never smaller than all of them
  obtain ⟨X, hX⟩ : ∃ X : ℤ → Blocks → ℝ, ∀ z ω, X z ω =
      u * (z : ℝ) + p * (0 - (z : ℝ)) + price (K - p) p Set.univ ω 0 n z 0 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Blocks → ℝ, ∀ ω, Y ω = heightAt K p (line u) ω n 0 + 1 +
      (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 / (d * R) := ⟨_, fun _ ↦ rfl⟩
  have hXi : ∀ z, ∫ ω, X z ω ∂blockLaw = u * (z : ℝ) + p * (0 - (z : ℝ)) +
      ∫ ω, price (K - p) p Set.univ ω 0 n z 0 ∂blockLaw := by
    intro z
    simp only [hX]
    rw [integral_add (integrable_const (u * (z : ℝ) + p * (0 - (z : ℝ))))
      (integrable_price_univ hp hpK n z 0), integral_const, probReal_univ, one_smul]
  have hXs : ∀ z ω, X z ω - ∫ ω', X z ω' ∂blockLaw = price (K - p) p Set.univ ω 0 n z 0 -
      ∫ ω', price (K - p) p Set.univ ω' 0 n z 0 ∂blockLaw := by
    intro z ω
    rw [hXi, hX]
    ring
  have hXp : ∀ z, (fun ω ↦ |X z ω - ∫ ω', X z ω' ∂blockLaw| ^ (k + 1)) =
      fun ω ↦ |price (K - p) p Set.univ ω 0 n z 0 -
        ∫ ω', price (K - p) p Set.univ ω' 0 n z 0 ∂blockLaw| ^ (k + 1) :=
    fun z ↦ funext fun ω ↦ by rw [hXs]
  have h1 : ∀ z ∈ S, Integrable (fun ω ↦ |X z ω - ∫ ω', X z ω' ∂blockLaw| ^ (k + 1)) blockLaw := by
    intro z _
    rw [hXp]
    exact integrable_abs_price_sub_pow hp hpK n z 0 _ (k + 1)
  have h2 : ∀ z ∈ S, ∫ ω, |X z ω - ∫ ω', X z ω' ∂blockLaw| ^ (k + 1) ∂blockLaw ≤ M := by
    intro z _
    rw [hXp, hM]
    exact H.integral_abs_price_sub_pow_le hp hpK hn z 0 (k + 1)
  have h3 : ∀ ω, ∃ z ∈ S, X z ω ≤ Y ω := by
    intro ω
    obtain ⟨z, hz, h4⟩ := exists_near hp hpK hd hu huK hR ω n
    refine ⟨z, ?_, ?_⟩
    · rw [hS]
      exact hz
    · rw [hX, hY]
      exact h4
  obtain ⟨hq1, hq2⟩ := H.integral_sq_le hp hpK hn
  have hi1 : Integrable (fun ω ↦ heightAt K p (line u) ω n 0 + 1) blockLaw :=
    (integrable_heightAt hA hp hpK n 0).add (integrable_const 1)
  have hi2 : Integrable (fun ω ↦ (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 / (d * R))
    blockLaw := hq1.div_const _
  have hYe : Y = fun ω ↦ heightAt K p (line u) ω n 0 + 1 +
      (price (K - p) p Set.univ ω 0 n 0 0 + 1) ^ 2 / (d * R) := funext hY
  have hYi : Integrable Y blockLaw := by
    rw [hYe]
    exact hi1.add hi2
  have h4 : ∫ ω, Y ω ∂blockLaw ≤ lineMean K n u + 1 + 32 * (n : ℝ) ^ 2 / (d * R) := by
    have h5 := H.integral_heightAt_line hu0 huK' n 0
    rw [Int.cast_zero, mul_zero, zero_add] at h5
    have h6 := div_le_div_of_nonneg_right hq2 hdR.le
    simp only [hY]
    rw [integral_add hi1 hi2, integral_add (integrable_heightAt hA hp hpK n 0)
      (integrable_const 1), integral_const, probReal_univ, one_smul, integral_div, h5]
    linarith
  have hne : S.Nonempty := ⟨0, by
    rw [hS]
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨z, -, h5⟩ := exists_mean_le hne hl hYi h1 h2 h3
  refine ⟨-z, ?_⟩
  have h6 := integral_price_shift (K - p) p n 0 (-z) z
  rw [zero_add, neg_add_cancel] at h6
  rw [hXi, hS1, h6] at h5
  rw [meanExcess_eq hp hpK, ← hM, Int.cast_neg]
  linarith

theorem exists_root {n : ℕ} (hn : 1 ≤ n) : ∃ x : ℝ, 1 ≤ x ∧ (n : ℝ) = x ^ 60 :=
  ⟨(n : ℝ) ^ (((60 : ℕ) : ℝ)⁻¹), Real.one_le_rpow (Nat.one_le_cast.2 hn)
    (inv_nonneg.2 (Nat.cast_nonneg 60)),
    (Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by norm_num)).symm⟩

/-- **For every density some place nearly attains the bound for the mean excess.** -/
theorem HeightsArePrices.exists_meanExcess_le_line (H : HeightsArePrices K p) (hp : 0 ≤ p)
    (hpK : p ≤ K) (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, d ≤ u → u ≤ K - d →
      ∀ (n : ℕ) (x : ℝ), 1 ≤ x → (n : ℝ) = x ^ 60 → ∃ y : ℤ, meanExcess K p n y ≤
        n * (speed K u - speed K p) + (u - p) * y + C * x ^ 31 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_lineMean_le (K := K) hd
  obtain ⟨F, hF⟩ : ∃ F, F = 2 * Real.exp 1 * ((119 + 1)! : ℝ) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hF]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le) (Nat.cast_nonneg _)
  have hd1 : 0 ≤ 32 / d := div_nonneg (by norm_num) hd.le
  refine ⟨C₁ + (1 + 32 / d + 1 + 3 * F), by linarith, fun u hu huK n x hx hnx ↦ ?_⟩
  have hx0 : 0 < x := one_pos.trans_le hx
  have hn : 1 ≤ n := by
    have h2 : (1 : ℝ) ≤ n := by
      rw [hnx]
      exact one_le_pow₀ hx
    exact_mod_cast h2
  have hl : 0 < x ^ 31 := pow_pos hx0 31
  have hl1 : 1 ≤ x ^ 31 := one_le_pow₀ hx
  have hs : Real.sqrt n = x ^ 30 := by
    have h2 : x ^ 60 = (x ^ 30) ^ 2 := by rw [← pow_mul]
    rw [hnx, h2]
    exact Real.sqrt_sq (pow_nonneg hx0.le 30)
  obtain ⟨y, hy⟩ := H.exists_meanExcess_le hp hpK hd hu huK hn (R := n ^ 2)
    (Nat.one_le_pow _ _ hn) hl 119
  refine ⟨y, hy.trans ?_⟩
  rw [← hF, hs, Nat.cast_pow]
  have h2 := h1 u hu huK x hx
  rw [← hnx] at h2
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hn)
  have h3 : 32 * (n : ℝ) ^ 2 / (d * (n : ℝ) ^ 2) ≤ 32 / d * x ^ 31 := by
    rw [mul_div_mul_right _ _ (one_pos.trans_le hn2).ne']
    exact le_mul_of_one_le_right hd1 hl1
  have h4 : (2 * (n : ℝ) ^ 2 + 1) * (F * (x ^ 30) ^ (119 + 1)) / (x ^ 31) ^ 119 ≤
      3 * F * x ^ 31 := by
    rw [div_le_iff₀ (pow_pos hl 119)]
    have h5 : (n : ℝ) ^ 2 * (x ^ 30) ^ (119 + 1) = x ^ 31 * (x ^ 31) ^ 119 := by
      have h6 : (60 * 2 + 30 * (119 + 1) : ℕ) = 31 + 31 * 119 := by norm_num
      calc (n : ℝ) ^ 2 * (x ^ 30) ^ (119 + 1) = x ^ (60 * 2 + 30 * (119 + 1)) := by
            rw [hnx, ← pow_mul, ← pow_mul, ← pow_add]
        _ = x ^ (31 + 31 * 119) := by rw [h6]
        _ = x ^ 31 * (x ^ 31) ^ 119 := by rw [pow_add, pow_mul]
    obtain ⟨P, hP⟩ : ∃ P, P = (x ^ 30) ^ (119 + 1) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (x ^ 31) ^ 119 := ⟨_, rfl⟩
    have hP0 : 0 ≤ P := by
      rw [hP]
      exact pow_nonneg (pow_nonneg hx0.le 30) _
    rw [← hP, ← hQ] at h5 ⊢
    have h7 : (2 * (n : ℝ) ^ 2 + 1) * (F * P) ≤ 3 * (n : ℝ) ^ 2 * (F * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hF0 hP0)
    refine h7.trans (le_of_eq ?_)
    calc 3 * (n : ℝ) ^ 2 * (F * P) = 3 * F * ((n : ℝ) ^ 2 * P) := by ring
      _ = 3 * F * (x ^ 31 * Q) := by rw [h5]
      _ = 3 * F * x ^ 31 * Q := by ring
  have h5 : (C₁ + (1 + 32 / d + 1 + 3 * F)) * x ^ 31 = C₁ * x ^ 31 + x ^ 31 + 32 / d * x ^ 31 +
      x ^ 31 + 3 * F * x ^ 31 := by ring
  rw [h5]
  linarith

/-! ### The list of properties -/

/-- **The mean excess has all properties in the list `MeanExcess`.** -/
theorem HeightsArePrices.meanExcess_mem (H : HeightsArePrices K p) (hp : 0 ≤ p) (hpK : p ≤ K) :
    MeanExcess (speed K) K p K (meanExcess K p) := by
  constructor
  · intro u hu n y
    have h1 := H.integral_heightAt_line hu.1 hu.2 n y
    have h2 : ∫ ω, heightAt K p (line u) ω n y ∂blockLaw ≤
        ∫ ω, (p * (y : ℝ) + price (K - p) p Set.univ ω 0 n 0 y) ∂blockLaw := by
      refine integral_mono (integrable_heightAt (admissible_line hu.1 hu.2) hp hpK n y)
        ((integrable_const _).add (integrable_price_univ hp hpK n 0 y)) fun ω ↦ ?_
      have h3 := heightAt_le (admissible_line hu.1 hu.2) hp hpK ω n y 0
      have h4 : line u 0 = 0 := by
        unfold line
        rw [Int.cast_zero, mul_zero]
      rw [h4, Int.cast_zero, sub_zero, zero_add] at h3
      exact h3
    rw [integral_add (integrable_const _) (integrable_price_univ hp hpK n 0 y), integral_const,
      probReal_univ, one_smul, h1] at h2
    have h3 := mul_speed_le hu.1 hu.2 (Nat.cast_nonneg (α := ℝ) n)
    rw [meanExcess_eq hp hpK]
    linarith
  · intro u hu ε hε
    obtain ⟨d, hd⟩ : ∃ d, d = min u (K - u) := ⟨_, rfl⟩
    have hd0 : 0 < d := by
      rw [hd]
      exact lt_min hu.1 (sub_pos.2 hu.2)
    have hdu : d ≤ u := by
      rw [hd]
      exact min_le_left _ _
    have hdK : d ≤ K - u := by
      rw [hd]
      exact min_le_right _ _
    obtain ⟨C, hC, h1⟩ := H.exists_meanExcess_le_line hp hpK hd0
    obtain ⟨N, hN⟩ := exists_nat_gt ((C / ε) ^ 60)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    obtain ⟨x, hx, hnx⟩ := exists_root ((le_max_right N 1).trans hn)
    obtain ⟨y, hy⟩ := h1 u hdu (by linarith) n x hx hnx
    refine ⟨y, hy.trans ?_⟩
    have hx0 : 0 < x := one_pos.trans_le hx
    have h2 : C / ε ≤ x := by
      by_contra h3
      have h4 := pow_le_pow_left₀ hx0.le (not_le.1 h3).le 60
      have h5 : (N : ℝ) ≤ n := Nat.cast_le.2 ((le_max_left N 1).trans hn)
      rw [← hnx] at h4
      linarith
    have h3 : C ≤ ε * x := by
      rw [div_le_iff₀ hε] at h2
      linarith
    have h4 : x * x ^ 31 ≤ x ^ 60 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hx (by norm_num)
    have h5 : C * x ^ 31 ≤ ε * n := by
      rw [hnx]
      calc C * x ^ 31 ≤ ε * x * x ^ 31 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hx0.le 31)
        _ = ε * (x * x ^ 31) := by ring
        _ ≤ ε * x ^ 60 := mul_le_mul_of_nonneg_left h4 hε.le
    linarith
  · intro n y y'
    have h1 : ∫ ω, price (K - p) p Set.univ ω 0 n 0 y ∂blockLaw ≤
        ∫ ω, (price (K - p) p Set.univ ω 0 n 0 y' + K * |(y : ℝ) - y'|) ∂blockLaw := by
      refine integral_mono (integrable_price_univ hp hpK n 0 y)
        ((integrable_price_univ hp hpK n 0 y').add (integrable_const _)) fun ω ↦ ?_
      have h2 := price_le_add_toll (sub_nonneg.2 hpK) hp (A := Set.univ)
        (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n 0 y' y
      have h3 : toll (K - p) p y' y ≤ K * |(y : ℝ) - y'| := by
        refine max_le ?_ ?_
        · refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.2 hpK)).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        · rw [abs_sub_comm]
          refine (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans ?_
          exact mul_le_mul_of_nonneg_right hpK (abs_nonneg _)
      change price (K - p) p Set.univ ω 0 n 0 y ≤
        price (K - p) p Set.univ ω 0 n 0 y' + K * |(y : ℝ) - y'|
      linarith
    rw [integral_add (integrable_price_univ hp hpK n 0 y') (integrable_const _), integral_const,
      probReal_univ, one_smul] at h1
    rw [meanExcess_eq hp hpK, meanExcess_eq hp hpK]
    linarith

end KExclusionFlux.KExclusion.Price
