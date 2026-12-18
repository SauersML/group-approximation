/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Main
public import SlowWalksOnTriangulations.Profile

/-!
# From functions with small changes to a larger power of `n`

If for every `R` there is a function of trees with mean 1, mean square at most `R` and squared changes
of order `R ^ (-β)` (`ProfilesExist`), then the relaxation time of the flip walk on triangulations is
at least of order `n ^ (3/2 + β/4)` (`slowerByAPower_of_profiles`).

The function is used for `R = n ^ (1/4)`. Its mean square controls how much of its mean comes from
trees with more than `n / 52` inner nodes, and the variance is then bounded from below as for the
square root of the number of leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter Topology
open scoped BinaryTree

section Level

theorem level_nonneg {F : BinaryTree Unit → ℝ} (hF : ∀ t, 0 ≤ F t) (i : ℕ) : 0 ≤ level F i :=
  div_nonneg (sum_nonneg fun t _ => hF t) (by positivity)

/-- The mean of `ψ` over one level, by its mean square and the weight of the level. -/
theorem level_le (ψ : BinaryTree Unit → ℝ) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    level ψ i ≤ a⁻¹ / 2 * level (fun t => ψ t ^ 2) i + a / 2 * be i := by
  have h1 : ∀ t ∈ trees i, ψ t ≤ a⁻¹ / 2 * ψ t ^ 2 + a / 2 := by
    intro t _
    have hi : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    have h : a⁻¹ / 2 * ψ t ^ 2 + a / 2 - ψ t = a⁻¹ / 2 * (ψ t - a) ^ 2 := by
      linear_combination (ψ t - a / 2) * hi
    have h0 : 0 ≤ a⁻¹ / 2 * (ψ t - a) ^ 2 := by positivity
    linarith
  have h2 : ∑ t ∈ trees i, ψ t ≤ a⁻¹ / 2 * ∑ t ∈ trees i, ψ t ^ 2 + catalan i * (a / 2) := by
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan,
      nsmul_eq_mul]
  simp only [level, be]
  calc (∑ t ∈ trees i, ψ t) / 4 ^ (i + 1)
      ≤ (a⁻¹ / 2 * ∑ t ∈ trees i, ψ t ^ 2 + catalan i * (a / 2)) / 4 ^ (i + 1) := by gcongr
    _ = _ := by ring

/-- Sums over the first component of an antidiagonal are weighted sums over the levels. -/
theorem sum_level (F : BinaryTree Unit → ℝ) (m : ℕ) (w : ℕ → ℝ) :
    ∑ ij ∈ antidiagonal m, (∑ t ∈ trees ij.1, F t) * 4 ^ ij.2 * w ij.1 =
      4 ^ (m + 1) * ∑ i ∈ range (m + 1), level F i * w i := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  dsimp only
  rw [level, show m + 1 = (i + 1) + (m - i) by omega, pow_add]
  have hq : (4 : ℝ) ^ (i + 1) * (4 ^ (i + 1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (-((∑ t ∈ trees i, F t) * 4 ^ (m - i) * w i)) * hq

variable {R D : ℝ} {ψ : BinaryTree Unit → ℝ}

/-- Large trees contribute little to the mean. -/
theorem tail_le (h : IsProfile R D ψ) {a : ℝ} (ha : 0 < a) {M N : ℕ} (hMN : M ≤ N) :
    ∑ i ∈ Ico M N, level ψ i ≤ a⁻¹ * R / 4 + a * zz M / 4 := by
  have h1 : ∑ i ∈ Ico M N, level (fun t => ψ t ^ 2) i ≤ R / 2 :=
    (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2) fun i _ _ =>
      level_nonneg (fun t => sq_nonneg (ψ t)) i).trans (h.square N)
  have h3 : ∑ i ∈ Ico M N, level ψ i ≤
      a⁻¹ / 2 * ∑ i ∈ Ico M N, level (fun t => ψ t ^ 2) i + a / 2 * ∑ i ∈ Ico M N, be i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => level_le ψ ha i
  rw [sum_be_tail M hMN] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a⁻¹ / 2 by positivity)
  have h5 := mul_pos ha (zz_pos N)
  linarith

/-- Small trees contribute nearly the whole mean. -/
theorem le_head (h : IsProfile R D ψ) {a : ℝ} (ha : 0 < a) (M : ℕ) :
    1 / 2 - (a⁻¹ * R / 4 + a * zz M / 4) ≤ ∑ i ∈ range M, level ψ i := by
  have h1 : ∀ᶠ N in atTop, ∑ i ∈ range N, level ψ i ≤
      ∑ i ∈ range M, level ψ i + (a⁻¹ * R / 4 + a * zz M / 4) := by
    filter_upwards [eventually_ge_atTop M] with N hN
    have h2 := tail_le h ha hN
    rw [← sum_range_add_sum_Ico _ hN]
    linarith
  have h3 := le_of_tendsto h.mean h1
  linarith

/-- The weighted sum in the lower bound for the variance. -/
theorem le_sum_weight (h : IsProfile R D ψ) {a : ℝ} (ha : 0 < a) {m M : ℕ} (hm : 152 ≤ m)
    (h52 : 52 * M ≤ m) (hsmall : a⁻¹ * R / 4 + a * zz M / 4 ≤ 1 / 128) :
    (m : ℝ) / 8 ≤ ∑ i ∈ range (m + 1), level ψ i * ((m : ℝ) - 13 * i - 38) := by
  have hm' : (152 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : M ≤ m + 1 := by omega
  have h52' : 52 * (M : ℝ) ≤ m := by exact_mod_cast h52
  have h1 := (le_head h ha M)
  have h2 := (tail_le h ha hM)
  have h3 : (m : ℝ) / 2 * ∑ i ∈ range M, level ψ i ≤
      ∑ i ∈ range M, level ψ i * ((m : ℝ) - 13 * i - 38) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h4 : (i : ℝ) ≤ M := by exact_mod_cast (mem_range.1 hi).le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (level_nonneg h.nonneg i)
  have h5 : -(13 * (m : ℝ)) * ∑ i ∈ Ico M (m + 1), level ψ i ≤
      ∑ i ∈ Ico M (m + 1), level ψ i * ((m : ℝ) - 13 * i - 38) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h4 : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_Ico.1 hi).2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (level_nonneg h.nonneg i)
  have h6 : (1 : ℝ) / 2 - 1 / 128 ≤ ∑ i ∈ range M, level ψ i := by linarith
  have h7 : ∑ i ∈ Ico M (m + 1), level ψ i ≤ 1 / 128 := by linarith
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (m : ℝ) / 2 by linarith)
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 13 * (m : ℝ) by linarith)
  rw [← sum_range_add_sum_Ico _ hM]
  linarith

end Level

section Numbers

theorem tail_small {R : ℝ} {m M : ℕ} (hR : 53248 ≤ R) (hRm : R ^ 4 = (m : ℝ) + 3)
    (hM : m < 52 * (M + 1)) : R * zz M ≤ 1 / 4096 := by
  have hz := zz_sq_le M
  have hz0 := zz_pos M
  have hR0 : 0 < R := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h0 : m + 1 ≤ 52 * (M + 1) := hM
  have h0' : (m : ℝ) + 1 ≤ 52 * ((M : ℝ) + 1) := by exact_mod_cast h0
  have h1 : (m : ℝ) + 3 ≤ 156 * (2 * M + 1) := by linarith
  have h2 : R ^ 4 * zz M ^ 2 ≤ 156 := by
    rw [hRm]
    have h := mul_le_mul_of_nonneg_right h1 (sq_nonneg (zz M))
    linarith
  have hR2 : (53248 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hR 2
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
  refine le_of_mul_le_mul_left ?_ (show 0 < R ^ 2 by positivity)
  calc R ^ 2 * (R * zz M) ^ 2 = R ^ 4 * zz M ^ 2 := by ring
    _ ≤ 156 := h2
    _ ≤ R ^ 2 * (1 / 4096) ^ 2 := by
        norm_num at hR2 ⊢
        linarith

theorem power_numbers {g V Q D m z s : ℝ} (hg : 0 ≤ g) (hQ : 0 < Q) (hD : 0 ≤ D) (hm : 1 ≤ m)
    (hz0 : 0 ≤ z) (hz : z ^ 2 * (2 * m + 3) ≤ 1) (hs : 0 < s) (hss : s ^ 2 = m + 3)
    (hA : g * V ≤ Q * (2 * D) * (1 / m) / 2)
    (hB : (Q * (m / 8)) ^ 2 ≤ V * (6 * ((m + 2) * (2 * m + 3) * (Q * z)))) :
    g * ((m + 3) * s) ≤ 49152 * D := by
  have hm0 : 0 < m := by linarith
  have h3 : g * (Q * (m / 8)) ^ 2 ≤
      Q * (2 * D) * (1 / m) / 2 * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) := by
    calc g * (Q * (m / 8)) ^ 2
        ≤ g * (V * (6 * ((m + 2) * (2 * m + 3) * (Q * z)))) := mul_le_mul_of_nonneg_left hB hg
      _ = g * V * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
  have h4 : (2 * m + 3) * z ≤ 2 * s := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have e1 : ((2 * m + 3) * z) ^ 2 = (2 * m + 3) * (z ^ 2 * (2 * m + 3)) := by ring
    have e2 : (2 * s) ^ 2 = 4 * (m + 3) := by linear_combination 4 * hss
    have e3 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * m + 3 by positivity)
    rw [e1, e2]
    linarith
  have h5 : g * m ^ 3 ≤ 384 * D * ((m + 2) * ((2 * m + 3) * z)) := by
    have hc : 0 < Q ^ 2 * (1 / m) / 64 := by positivity
    have hi : 1 / m * m = 1 := one_div_mul_cancel hm0.ne'
    have e1 : Q ^ 2 * (1 / m) / 64 * (g * m ^ 3) = g * (Q * (m / 8)) ^ 2 := by
      linear_combination (Q ^ 2 * g * m ^ 2 / 64) * hi
    have e2 : Q ^ 2 * (1 / m) / 64 * (384 * D * ((m + 2) * ((2 * m + 3) * z))) =
        Q * (2 * D) * (1 / m) / 2 * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) := by ring
    refine le_of_mul_le_mul_left ?_ hc
    rw [e1, e2]
    exact h3
  have hX : (m + 2) * ((2 * m + 3) * z) ≤ 2 * ((m + 3) * s) := by
    have h := mul_le_mul_of_nonneg_left h4 (show 0 ≤ m + 2 by positivity)
    linarith
  have h6 := h5.trans (mul_le_mul_of_nonneg_left hX (show 0 ≤ 384 * D by positivity))
  have h7 : (m + 3) ^ 3 ≤ 64 * m ^ 3 := by
    have h := pow_le_pow_left₀ (show 0 ≤ m + 3 by positivity) (show m + 3 ≤ 4 * m by linarith) 3
    linarith
  have h8 : g * ((m + 3) * s) * ((m + 3) * s) ≤ 49152 * D * ((m + 3) * s) := by
    calc g * ((m + 3) * s) * ((m + 3) * s) = g * (m + 3) ^ 3 := by
          linear_combination g * (m + 3) ^ 2 * hss
      _ ≤ g * (64 * m ^ 3) := mul_le_mul_of_nonneg_left h7 hg
      _ ≤ 49152 * D * ((m + 3) * s) := by linarith
  exact le_of_mul_le_mul_right h8 (by positivity)

theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]

end Numbers

/-- A variational bound for all leaves together, for a profile, gives a bound for the gap `g`. -/
theorem gap_le_of_variance {R D g : ℝ} {ψ : BinaryTree Unit → ℝ} (h : IsProfile R D ψ) {m : ℕ}
    (hm : 152 ≤ m) (hR : 53248 ≤ R) (hRm : R ^ 4 = (m : ℝ) + 3) (hg : 0 ≤ g)
    (hA : g * ∑ k ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path ψ t k - treeMean (path ψ) (m + 1) k) ^ 2 ≤
      (∑ ij ∈ antidiagonal m, 2 * (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) * 4 ^ ij.2) *
        (1 / (m : ℝ)) / 2) :
    g * (((m : ℝ) + 3) * √((m : ℝ) + 3)) ≤ 49152 * D := by
  have hm1 : 1 ≤ m := by omega
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hR0 : 0 < R := by linarith
  have hD : 0 ≤ D := by
    have h0 := h.change 0
    rwa [range_zero, sum_empty] at h0
  obtain ⟨M, h52, hM⟩ : ∃ M, 52 * M ≤ m ∧ m < 52 * (M + 1) := ⟨m / 52, by omega, by omega⟩
  have hsmall : (64 * R)⁻¹ * R / 4 + 64 * R * zz M / 4 ≤ 1 / 128 := by
    have h1 := tail_small hR hRm hM
    have hi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
    have h2 : (64 * R)⁻¹ * R / 4 = 1 / 256 := by
      rw [mul_inv]
      linear_combination (1 / 256) * hi
    rw [h2]
    linarith
  have hp : (0 : ℝ) < 4 ^ (m + 1) := by positivity
  have hQ : (4 : ℝ) ^ (m + 1) * zz (m + 1) = (m + 1).centralBinom := by
    rw [zz]
    exact mul_div_same_eq _ hp.ne'
  have hz : zz (m + 1) ^ 2 * (2 * (m : ℝ) + 3) ≤ 1 := by
    have h1 := zz_sq_le (m + 1)
    push_cast at h1
    linarith
  -- the variance from below
  have hL : (4 : ℝ) ^ (m + 1) * ((m : ℝ) / 8) ≤ ∑ ij ∈ antidiagonal m,
      (∑ t ∈ trees ij.1, ψ t) * 4 ^ ij.2 * ((m : ℝ) - 13 * ij.1 - 38) := by
    have h1 : ∑ ij ∈ antidiagonal m,
          (∑ t ∈ trees ij.1, ψ t) * 4 ^ ij.2 * ((m : ℝ) - 13 * ij.1 - 38) =
        4 ^ (m + 1) * ∑ i ∈ range (m + 1), level ψ i * ((m : ℝ) - 13 * i - 38) :=
      sum_level ψ m fun i => (m : ℝ) - 13 * i - 38
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (le_sum_weight h (show 0 < 64 * R by positivity) hm h52 hsmall) hp.le
  have hB := sq_le_variance ψ h.nonneg m (by positivity) hL
  rw [← hQ] at hB
  -- the energy from above
  have hE : ∑ ij ∈ antidiagonal m, 2 * (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) *
      4 ^ ij.2 ≤ 4 ^ (m + 1) * (2 * D) := by
    have h1 : ∑ ij ∈ antidiagonal m,
          (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) * 4 ^ ij.2 * 2 =
        4 ^ (m + 1) * ∑ i ∈ range (m + 1), level (fun t => inside ψ t + 2 * join ψ t) i * 2 :=
      sum_level (fun t => inside ψ t + 2 * join ψ t) m fun _ => 2
    have h2 : ∑ ij ∈ antidiagonal m, 2 * (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) *
        4 ^ ij.2 = ∑ ij ∈ antidiagonal m,
          (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) * 4 ^ ij.2 * 2 :=
      sum_congr rfl fun ij _ => by ring
    rw [h2, h1, ← sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have h3 := h.change (m + 1)
    linarith
  have hA' := hA.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hE (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)) zero_le_two)
  exact power_numbers hg hp hD hm1' (zz_pos _).le hz (Real.sqrt_pos.2 (by positivity))
    (Real.sq_sqrt (by positivity)) hA' hB

/-- **The gap of the flip walk, bounded by the changes of a profile.** -/
theorem gap_of_profile {R D : ℝ} {ψ : BinaryTree Unit → ℝ} (h : IsProfile R D ψ) {m : ℕ}
    (hm : 152 ≤ m) (hR : 53248 ≤ R) (hRm : R ^ 4 = (m : ℝ) + 3) :
    (1 - secondEigenvalue (walk (m + 1 + 2))) * (((m : ℝ) + 3) * √((m : ℝ) + 3)) ≤ 49152 * D := by
  have hm1 : 1 ≤ m := by omega
  exact gap_le_of_variance h hm hR hRm
    (sub_pos.2 (secondEigenvalue_lt_one (isWalk_walk hm1) (walk_connected hm1))).le
    (gap_mul_sum_variance_le_path ψ hm1)

/-- **Profiles give a relaxation time of order at least `n ^ (3/2 + β/4)`.** -/
theorem slowerByAPower_of_profiles (h : ProfilesExist) : SlowerByAPower := by
  obtain ⟨β, C, hβ, hP⟩ := h
  have hK : 0 < 49152 * |C| + 1 := by positivity
  refine ⟨1 / (49152 * |C| + 1), β / 4, by positivity, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 53248, eventually_ge_atTop 155] with n hR hn
  obtain ⟨m, hm, rfl⟩ : ∃ m, 152 ≤ m ∧ n = m + 1 + 2 := ⟨n - 3, by omega, by omega⟩
  have hcast : ((m + 1 + 2 : ℕ) : ℝ) = (m : ℝ) + 3 := by
    push_cast
    ring
  rw [hcast] at hR ⊢
  have hp : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ((m : ℝ) + 3) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hRdef] at hR
  have hR4 : R ^ 4 = (m : ℝ) + 3 := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  obtain ⟨ψ, hψ⟩ := hP R (by linarith)
  have hm1 : 1 ≤ m := by omega
  have h1 := gap_of_profile hψ hm hR hR4
  have h6 : 0 < 1 - secondEigenvalue (walk (m + 1 + 2)) :=
    sub_pos.2 (secondEigenvalue_lt_one (isWalk_walk hm1) (walk_connected hm1))
  have hRβ : R ^ (-β) * ((m : ℝ) + 3) ^ (β / 4) = 1 := by
    rw [hRdef, ← Real.rpow_mul hp.le, ← Real.rpow_add hp,
      show (1 / 4 * -β + β / 4 : ℝ) = 0 by ring, Real.rpow_zero]
  have hpow : ((m : ℝ) + 3) ^ (3 / 2 + β / 4 : ℝ) =
      ((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4) := by
    rw [Real.rpow_add hp, rpow_three_halves hp]
  have h9 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le (β / 4))
  have h10 : 49152 * (C * R ^ (-β)) * ((m : ℝ) + 3) ^ (β / 4) = 49152 * C := by
    linear_combination 49152 * C * hRβ
  have h11 : ((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4) *
      (1 - secondEigenvalue (walk (m + 1 + 2))) ≤ 49152 * |C| + 1 := by
    have h12 := le_abs_self C
    rw [h10] at h9
    linarith
  rw [relaxationTime, le_div_iff₀ h6, hpow]
  calc 1 / (49152 * |C| + 1) *
        (((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4)) *
          (1 - secondEigenvalue (walk (m + 1 + 2)))
      = ((m : ℝ) + 3) * √((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (β / 4) *
          (1 - secondEigenvalue (walk (m + 1 + 2))) / (49152 * |C| + 1) := by ring
    _ ≤ 1 := (div_le_one hK).2 h11

end SlowWalksOnTriangulations
