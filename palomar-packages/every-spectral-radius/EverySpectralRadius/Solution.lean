/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.FreeProductRadius
public import EverySpectralRadius.Interval
public import EverySpectralRadius.Spread
public import Mathlib

/-!
# The four compared theorems

The statements are those of `EverySpectralRadius/Challenge.lean`, and the definitions are those of
`EverySpectralRadius/Defs.lean`. The proof is in the other files, in this order.

* `Walk.lean`, `Quad.lean`, `Generating.lean`, `Rad.lean`: random walks and their radius.
* `TwoDoors.lean`, `FreeProduct.lean`, `Door.lean`, `Converse.lean`, `Cert.lean`: the radius of a walk on a
  free product. `FreeProductRadius.lean` puts this into one formula, for use elsewhere; the proof of the four
  theorems does not need it.
* `Big.lean`, `Words.lean`, `Second.lean`, `Gain.lean`: the family of groups, and how much one relation adds.
* `IntervalLemma.lean`, `Greedy.lean`: the radii of the family fill an interval.
* `Spread.lean`: from an interval to all numbers in `(0,1]`, by standing still and by powers.
* `Gens.lean`, `Interval.lean`: from weights to sets of generators.

The third theorem says for how many generators there is an interval. The fourth follows since for large `j`
the intervals for `j` and `j + 1` times as many generators overlap.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter

namespace EverySpectralRadius

/-- **Every number above `0` and up to `1` is the spectral radius of a group.** The set `S` of
generators is finite and symmetric, and it does not contain `1`. -/
theorem exists_spectralRadius_eq {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        spectralRadius (fun x : S => (x : G)) = r := by
  obtain ⟨H, _, K, hK, hq, hr⟩ := exists_law' h0 h1
  obtain ⟨N, hN, m, hm⟩ := exists_denominator hq
  obtain ⟨G, hG, S, h2, h3, h4, -, h5⟩ := exists_finset_card hK hN hm hr
  exact ⟨G, hG, S, h2, h3, h4, h5⟩

/-- **Open Problem 7.1 of Kassabov and Pak**: `X_ρ = (0,1]`. -/
theorem openProblem71 : XRho = Set.Ioc 0 1 := by
  apply Set.Subset.antisymm
  · rintro r ⟨k, hk, G, _, s, hs, rfl⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact spectralRadius_mem hs.symm
  · rintro r ⟨h0, h1⟩
    obtain ⟨G, _, S, -, hinv, hgen, hr⟩ := exists_spectralRadius_eq h0 h1
    have hne : Nonempty S := by
      by_contra h2
      rw [not_nonempty_iff] at h2
      have h3 : spectralRadius (fun x : S => (x : G)) = 0 := by
        unfold spectralRadius
        simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero, zero_mul]
        exact limsup_const 0
      rw [h3] at hr
      exact h0.ne hr
    have h2 := mem_XRhoK (isSymmGen_coe hinv hgen)
    rw [hr] at h2
    exact ⟨_, Fintype.card_pos, h2⟩

/-- **An interval of spectral radii for every large number of generators.** For every `k ≥ 465920` there
are `a < b` such that each number between `a` and `b` is the spectral radius of a group with a finite
symmetric set `S` of exactly `k` generators, without `1`. -/
theorem exists_interval_card : ∀ k : ℕ, 465920 ≤ k → ∃ a b : ℝ, a < b ∧
    ∀ r, a < r → r < b → ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        S.card = k ∧ spectralRadius (fun x : S => (x : G)) = r := by
  intro k hk
  obtain ⟨a, b, -, hab, -, h⟩ := exists_interval_mul
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨a, b, hab, fun r h1 h2 => ?_⟩
    obtain ⟨G, hG, S, k1, k2, k3, k4, k5⟩ := h 1 one_pos r h1 h2
    exact ⟨G, hG, S, k1, k2, k3, by omega, k5⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((465920 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact Nat.cast_pos.2 (by norm_num)
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.2 hi
  have hKi : 0 < K + i := add_pos hK0 hi0
  refine ⟨(K * a + i) / (K + i), (K * b + i) / (K + i), ?_, fun y h2 h3 => ?_⟩
  · rw [div_lt_div_iff_of_pos_right hKi]
    linarith [mul_lt_mul_of_pos_left hab hK0]
  · rw [div_lt_iff₀ hKi] at h2
    rw [lt_div_iff₀ hKi] at h3
    have h4 : a < (y * (K + i) - i) / K := by
      rw [lt_div_iff₀ hK0]
      linarith
    have h5 : (y * (K + i) - i) / K < b := by
      rw [div_lt_iff₀ hK0]
      linarith
    obtain ⟨G, _, S, h6, h7, -, h8, h9⟩ := h 1 one_pos _ h4 h5
    rw [mul_one] at h8
    have hne : S.Nonempty := by
      rw [← card_pos, h8]
      norm_num
    obtain ⟨G', hG', S', k1, k2, k3, k4, k5⟩ := exists_finset_add hne h6 h7 hi
    refine ⟨G', hG', S', k1, k2, k3, by rw [k4, h8], ?_⟩
    rw [k5, h9, h8, ← hK, mul_div_cancel₀ _ hK0.ne', sub_add_cancel, mul_div_cancel_right₀ _ hKi.ne']

/-- **Every large real number is a growth rate of closed paths**, that is, `|S| ρ(G,S)` for a group `G`
with a finite symmetric set `S` of generators, without `1`. This answers Question 4.2 of Bell, Liu and
Mishna for all numbers from `y₀` on. -/
theorem exists_card_mul_spectralRadius_eq :
    ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → ∃ (G : Type) (_ : Group G) (S : Finset G),
      (1 : G) ∉ S ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
        (S.card : ℝ) * spectralRadius (fun x : S => (x : G)) = y := by
  obtain ⟨a, b, ha, hab, -, h⟩ := exists_interval_mul
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((465920 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact Nat.cast_pos.2 (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  have hac : 0 < c - a := by linarith
  have hcb : c < b := by linarith
  have hc0 : 0 < c := by linarith
  have hMc : 0 < M * c := mul_pos hM0 hc0
  refine ⟨(c / (c - a) + 1) * (M * c), fun y hy => ?_⟩
  -- the number `j` is the least one with `y ≤ j * M * c`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = y / (M * c) := ⟨_, rfl⟩
  have hyt : y = t * (M * c) := by rw [ht, div_mul_cancel₀ _ hMc.ne']
  have ht1 : c / (c - a) + 1 ≤ t := by rw [ht, le_div_iff₀ hMc]; exact hy
  have ht2 : c < (c - a) * t := by
    have h1 := mul_le_mul_of_nonneg_left ht1 hac.le
    rw [mul_add, mul_div_cancel₀ _ hac.ne'] at h1
    linarith
  have ht0 : 0 < t := by
    have h1 : 0 < c / (c - a) := div_pos hc0 hac
    linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈t⌉₊ := ⟨_, rfl⟩
  have hj1 : t ≤ j := by rw [hj]; exact Nat.le_ceil t
  have hj2 : (j : ℝ) < t + 1 := by rw [hj]; exact Nat.ceil_lt_add_one ht0.le
  have hj0 : (0 : ℝ) < j := ht0.trans_le hj1
  have hMj : 0 < M * j := mul_pos hM0 hj0
  have h1 : a < y / (M * j) := by
    rw [lt_div_iff₀ hMj, hyt]
    have h2 : a * j ≤ a * (t + 1) := mul_le_mul_of_nonneg_left hj2.le ha
    have h3 : a * j < c * t := by linarith
    have h4 := mul_lt_mul_of_pos_left h3 hM0
    linarith
  have h2 : y / (M * j) < b := by
    rw [div_lt_iff₀ hMj, hyt]
    have h3 := mul_le_mul_of_nonneg_right hj1 hMc.le
    have h4 := mul_lt_mul_of_pos_right hcb hMj
    linarith
  obtain ⟨G, hG, S, h3, h4, h5, h6, h7⟩ := h j (Nat.cast_pos.1 hj0) _ h1 h2
  refine ⟨G, hG, S, h3, h4, h5, ?_⟩
  have h8 : ((465920 * j : ℕ) : ℝ) = M * j := by rw [hM, Nat.cast_mul]
  rw [h7, h6, h8, mul_div_cancel₀ _ hMj.ne']

end EverySpectralRadius
