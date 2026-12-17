/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# The sums over all places

Here `D x` is the scale of a place `x`, and the places are divided into crowded ones and others. The two lemmas are pure
computations with real numbers.

* `stage_sum_le`: the cost of one stage `i` at all places is at most a constant times `(4 / 5) ^ i * θ ^ (-d) * M`. So the
  stages together cost at most a constant times `θ ^ (-d) * M`. This uses `d ≥ 3`.
* `last_sum_le`: the same bound for the segments that begin at the net points.
-/

@[expose] public section

namespace LightRoadNetworks

#report in /-- Three inequalities between powers, for `φ = θ * (5 / 4) ^ i`. -/
theorem stage_powers {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (i : ℕ) :
    (θ * (5 / 4) ^ i)⁻¹ * (θ ^ 2)⁻¹ ≤ (4 / 5) ^ i * (θ ^ d)⁻¹ ∧
      ((θ * (5 / 4) ^ i) ^ d)⁻¹ ≤ (4 / 5) ^ i * (θ ^ d)⁻¹ ∧
        (1 + (i : ℝ)) * ((θ * (5 / 4) ^ i) ^ d)⁻¹ ≤ 4 * ((4 / 5) ^ i * (θ ^ d)⁻¹) := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (5 / 4) ^ i := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (4 / 5) ^ i := ⟨_, rfl⟩
  have hXy : X * y = 1 := by
    rw [hX, hy, ← mul_pow]
    norm_num
  have hy0 : 0 < y := by
    rw [hy]
    positivity
  have hy1 : y ≤ 1 := by
    rw [hy]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hX' : X⁻¹ = y := inv_eq_of_mul_eq_one_right hXy
  have hXi : 1 + (i : ℝ) ≤ 4 * X := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 4 by norm_num) i
    have h2 : (1 + 1 / 4 : ℝ) = 5 / 4 := by norm_num
    rw [h2, ← hX] at h1
    linarith
  have hT : 0 < (θ ^ d)⁻¹ := by positivity
  have e : ((θ * X) ^ d)⁻¹ = y ^ d * (θ ^ d)⁻¹ := by
    rw [mul_pow, mul_inv, ← inv_pow X, hX', mul_comm]
  rw [← hX, ← hy, e]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (θ * X)⁻¹ * (θ ^ 2)⁻¹ = y * (θ ^ 3)⁻¹ := by
      rw [mul_inv, hX', pow_succ θ 2, mul_inv]
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hy0.le
    exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hθ.le hθ1 hd)
  · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hy0.le hy1 (lt_of_lt_of_le (Nat.succ_pos 2) hd).ne') hT.le
  · have h1 : y ^ d ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by linarith)
    have h2 : (1 + (i : ℝ)) * y ^ d ≤ 4 * X * y ^ 2 :=
      mul_le_mul hXi h1 (by positivity) (by rw [hX]; positivity)
    have h3 : 4 * X * y ^ 2 = 4 * y := by
      calc 4 * X * y ^ 2 = 4 * (X * y) * y := by ring
        _ = 4 * y := by rw [hXy, mul_one]
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_right h2 hT.le
    linarith

#report in /-- The geometric series with quotient `4 / 5`. -/
theorem sum_pow_le (n : ℕ) : ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i ≤ 5 := by
  have h : ∑ i ∈ Finset.range n, (4 / 5 : ℝ) ^ i = 5 - 5 * (4 / 5) ^ n := by
    induction n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, pow_zero]
      norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have h1 : (0 : ℝ) < (4 / 5) ^ n := by positivity
  linarith

variable {α : Type*} (I : Finset α) (cr : α → Prop) [DecidablePred cr] (g D : α → ℝ)

#report in /-- **One stage at all places.** -/
theorem stage_sum_le {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (i : ℕ) (β : α → ℝ) {M CA CF CB CJ : ℝ}
    (hM : 0 ≤ M) (hCA : 0 ≤ CA) (hCF : 0 ≤ CF) (hCB : 0 ≤ CB) (hCJ : 0 ≤ CJ) (hD : ∀ x, 0 ≤ D x)
    (h1 : ∑ x ∈ I with cr x, g x ≤ CA * (1 + i) * ((θ * (5 / 4) ^ i) ^ d)⁻¹ * M)
    (h2 : ∀ x ∈ I, ¬ cr x → g x ≤ CF * (D x * ((θ * (5 / 4) ^ i)⁻¹ + β x ^ 2 * ((θ * (5 / 4) ^ i) ^ d)⁻¹)))
    (h3 : ∑ x ∈ I, D x ≤ CB * (θ ^ 2)⁻¹ * M) (h4 : ∑ x ∈ I, β x ^ 2 * D x ≤ CJ * M) :
    ∑ x ∈ I, g x ≤ (4 * CA + CF * (CB + CJ)) * ((θ ^ d)⁻¹ * M) * (4 / 5) ^ i := by
  obtain ⟨p1, p2, p3⟩ := stage_powers hd hθ hθ1 i
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = θ * (5 / 4) ^ i := ⟨_, rfl⟩
  have hφ0 : 0 < φ := by
    rw [hφ]
    positivity
  rw [← hφ] at h1 h2 p1 p2 p3
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (4 / 5) ^ i * (θ ^ d)⁻¹ := ⟨_, rfl⟩
  rw [← hQ] at p1 p2 p3
  have hφi : 0 ≤ φ⁻¹ := (inv_pos.2 hφ0).le
  have hφd : 0 ≤ (φ ^ d)⁻¹ := by positivity
  have h5 : ∑ x ∈ I with ¬ cr x, g x ≤ CF * (φ⁻¹ * ∑ x ∈ I, D x + (φ ^ d)⁻¹ * ∑ x ∈ I, β x ^ 2 * D x) := by
    have h6 : ∑ x ∈ I with ¬ cr x, g x ≤ ∑ x ∈ I with ¬ cr x, CF * (D x * (φ⁻¹ + β x ^ 2 * (φ ^ d)⁻¹)) :=
      Finset.sum_le_sum fun x hx ↦ h2 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    refine h6.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ ?_).trans (le_of_eq ?_))
    · exact mul_nonneg hCF (mul_nonneg (hD x) (add_nonneg hφi (mul_nonneg (sq_nonneg _) hφd)))
    · rw [← Finset.mul_sum, Finset.mul_sum I _ φ⁻¹, Finset.mul_sum I _ (φ ^ d)⁻¹, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
  have h6 : φ⁻¹ * ∑ x ∈ I, D x ≤ CB * (Q * M) := by
    refine (mul_le_mul_of_nonneg_left h3 hφi).trans ?_
    have h7 := mul_le_mul_of_nonneg_left p1 (mul_nonneg hCB hM)
    linarith
  have h7 : (φ ^ d)⁻¹ * ∑ x ∈ I, β x ^ 2 * D x ≤ CJ * (Q * M) := by
    refine (mul_le_mul_of_nonneg_left h4 hφd).trans ?_
    have h8 := mul_le_mul_of_nonneg_left p2 (mul_nonneg hCJ hM)
    linarith
  have h8 : CA * (1 + i) * (φ ^ d)⁻¹ * M ≤ 4 * CA * (Q * M) := by
    have h9 := mul_le_mul_of_nonneg_left p3 (mul_nonneg hCA hM)
    linarith
  have h9 := mul_le_mul_of_nonneg_left (add_le_add h6 h7) hCF
  rw [← Finset.sum_filter_add_sum_filter_not I cr g]
  have h10 : (4 * CA + CF * (CB + CJ)) * ((θ ^ d)⁻¹ * M) * (4 / 5) ^ i =
      4 * CA * (Q * M) + CF * (CB * (Q * M) + CJ * (Q * M)) := by
    rw [hQ]
    ring
  rw [h10]
  linarith

#report in /-- **The segments that begin at the net points.** Here `n x` is the number of net points near `x`, and `E x` is their
distance, so that `D x = 2 ^ m * E x`. -/
theorem last_sum_le {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (m : ℕ) (hm : 2 ^ m * θ ^ 2 ≤ 16)
    (n E : α → ℝ) {M CA C₀ CB c z : ℝ} (hM : 0 ≤ M) (hCA : 0 ≤ CA) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c) (hz : z ≤ 2 * θ ^ 2)
    (hn : ∀ x, 0 ≤ n x) (hE : ∀ x, 0 ≤ E x) (hDE : ∀ x, D x = 2 ^ m * E x) (hg : ∀ x, g x = c * D x * z * n x)
    (h1 : ∑ x ∈ I with cr x, n x * E x ≤ CA * (m + 6) * M) (h2 : ∀ x ∈ I, ¬ cr x → n x * E x ≤ C₀ * D x)
    (h3 : ∑ x ∈ I, D x ≤ CB * (θ ^ 2)⁻¹ * M) (hCB : 0 ≤ CB) :
    ∑ x ∈ I, g x ≤ 32 * c * (96 * CA + C₀ * CB) * ((θ ^ d)⁻¹ * M) := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hD : ∀ x, 0 ≤ D x := fun x ↦ by
    rw [hDE]
    exact mul_nonneg (by positivity) (hE x)
  have h2m : (2 : ℝ) ^ m ≤ 16 * (θ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hθ2]
    exact hm
  have hm6 : (m : ℝ) + 6 ≤ 96 * (θ ^ 2)⁻¹ := by
    have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) m
    have h5 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h5] at h4
    have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hinv : (θ ^ 2)⁻¹ ≤ (θ ^ d)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one hθ.le hθ1 (by linarith))
  have h4 : ∀ x, g x ≤ 32 * c * (n x * E x) := by
    intro x
    have h5 : c * D x * z * n x ≤ c * D x * (2 * θ ^ 2) * n x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (mul_nonneg hc (hD x))) (hn x)
    have h6 : c * D x * (2 * θ ^ 2) * n x = 2 * c * (n x * E x) * (2 ^ m * θ ^ 2) := by
      rw [hDE]
      ring
    have h7 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * c * (n x * E x) from
      mul_nonneg (mul_nonneg zero_le_two hc) (mul_nonneg (hn x) (hE x)))
    rw [hg]
    linarith
  have h5 : ∑ x ∈ I with ¬ cr x, n x * E x ≤ C₀ * ∑ x ∈ I, D x := by
    have h6 : ∑ x ∈ I with ¬ cr x, n x * E x ≤ ∑ x ∈ I with ¬ cr x, C₀ * D x :=
      Finset.sum_le_sum fun x hx ↦ h2 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    refine h6.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
      mul_nonneg hC₀ (hD x)).trans (le_of_eq (Finset.mul_sum _ _ _).symm))
  have h6 : ∑ x ∈ I, n x * E x ≤ (96 * CA + C₀ * CB) * ((θ ^ d)⁻¹ * M) := by
    rw [← Finset.sum_filter_add_sum_filter_not I cr fun x ↦ n x * E x]
    have h7 := mul_le_mul_of_nonneg_left (hm6.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))) (mul_nonneg hCA hM)
    have h8 := mul_le_mul_of_nonneg_left h3 hC₀
    have h9 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg hC₀ hCB) hM)
    linarith
  calc ∑ x ∈ I, g x ≤ ∑ x ∈ I, 32 * c * (n x * E x) := Finset.sum_le_sum fun x _ ↦ h4 x
    _ = 32 * c * ∑ x ∈ I, n x * E x := (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * c * ((96 * CA + C₀ * CB) * ((θ ^ d)⁻¹ * M)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 32 * c * (96 * CA + C₀ * CB) * ((θ ^ d)⁻¹ * M) := by ring

end LightRoadNetworks
