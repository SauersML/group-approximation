/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Converse
public import Mathlib

/-!
# Return probabilities as sums over words

The return series of a walk is a sum over all words in the steps whose product is `1`. The sums are
taken in `ℝ≥0∞`, so nothing has to be said about convergence.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace EverySpectralRadius

variable {G : Type*} [Group G]

/-- The weight of a word: the product of the weights of its letters, times `z` to its length. -/
noncomputable def lw (L : Law G) (z : ℝ) (s : List L.ι) : ℝ≥0∞ :=
  ENNReal.ofReal (z ^ s.length * (s.map L.w).prod)

theorem lw_cons (L : Law G) {z : ℝ} (hz : 0 ≤ z) (j : L.ι) (s : List L.ι) :
    lw L z (j :: s) = ENNReal.ofReal (z * L.w j) * lw L z s := by
  unfold lw
  rw [← ENNReal.ofReal_mul (mul_nonneg hz (L.w_pos j).le), List.length_cons, List.map_cons,
    List.prod_cons, pow_succ]
  congr 1; ring

theorem cons_injective {ι : Type*} : Function.Injective fun p : ι × List ι => p.1 :: p.2 := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact Prod.ext h1 h2

open Classical in
/-- The words of length `n`. -/
theorem tsum_length (L : Law G) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) (x : G) :
    ∑' s : List L.ι, (if s.length = n ∧ (s.map L.g).prod = x then lw L z s else 0) =
      ENNReal.ofReal (z ^ n * L.prob n x) := by
  induction n generalizing x with
  | zero =>
    rw [tsum_eq_single []]
    · rw [L.prob_zero]
      by_cases hx : x = 1
      · simp [hx, lw]
      · have hx' : ¬ (1 : G) = x := fun h => hx h.symm
        simp [hx', dirac_of_ne hx]
    · intro s hs
      rw [ite_eq_right]
      rintro ⟨h, _⟩
      exact hs (List.length_eq_zero_iff.1 h)
  | succ n ih =>
    have h1 : Function.support (fun s : List L.ι =>
        if s.length = n + 1 ∧ (s.map L.g).prod = x then lw L z s else 0) ⊆
        Set.range fun p : L.ι × List L.ι => p.1 :: p.2 := by
      intro s hs
      cases s with
      | nil => exact (hs (ite_eq_right fun h => absurd h.1 (by simp))).elim
      | cons j s => exact ⟨(j, s), rfl⟩
    have h5 : ∀ j ∈ (univ : Finset L.ι),
        0 ≤ z ^ (n + 1) * (L.w j * L.prob n ((L.g j)⁻¹ * x)) := fun j _ =>
      mul_nonneg (pow_nonneg hz _) (mul_nonneg (L.w_pos j).le (L.prob_nonneg n _))
    rw [← cons_injective.tsum_eq h1, tsum_prod', tsum_fintype, L.prob_succ, Law.T, mul_sum,
      ENNReal.ofReal_sum_of_nonneg h5]
    refine sum_congr rfl fun j _ => ?_
    have h2 : ∀ s : List L.ι, (if (j :: s).length = n + 1 ∧ ((j :: s).map L.g).prod = x then
        lw L z (j :: s) else 0) = ENNReal.ofReal (z * L.w j) *
          (if s.length = n ∧ (s.map L.g).prod = (L.g j)⁻¹ * x then lw L z s else 0) := by
      intro s
      have h3 : ((j :: s).length = n + 1 ∧ ((j :: s).map L.g).prod = x) ↔
          (s.length = n ∧ (s.map L.g).prod = (L.g j)⁻¹ * x) := by
        rw [List.length_cons, Nat.succ_inj, List.map_cons, List.prod_cons, eq_inv_mul_iff_mul_eq]
      by_cases h4 : s.length = n ∧ (s.map L.g).prod = (L.g j)⁻¹ * x
      · rw [ite_eq_left h4, ite_eq_left (h3.2 h4), lw_cons L hz]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h3.1 h), mul_zero]
    calc ∑' s : List L.ι, (if (j :: s).length = n + 1 ∧ ((j :: s).map L.g).prod = x then
          lw L z (j :: s) else 0) = ∑' s : List L.ι, ENNReal.ofReal (z * L.w j) *
          (if s.length = n ∧ (s.map L.g).prod = (L.g j)⁻¹ * x then lw L z s else 0) :=
          tsum_congr h2
      _ = ENNReal.ofReal (z * L.w j) * ENNReal.ofReal (z ^ n * L.prob n ((L.g j)⁻¹ * x)) := by
          rw [ENNReal.tsum_mul_left, ih]
      _ = ENNReal.ofReal (z ^ (n + 1) * (L.w j * L.prob n ((L.g j)⁻¹ * x))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hz (L.w_pos j).le), pow_succ]
          congr 1; ring

open Classical in
/-- All words. -/
theorem tsum_words (L : Law G) {z : ℝ} (hz : 0 ≤ z) (x : G) :
    ∑' s : List L.ι, (if (s.map L.g).prod = x then lw L z s else 0) =
      ∑' n, ENNReal.ofReal (z ^ n * L.prob n x) := by
  rw [← tsum_congr fun n => tsum_length L hz n x, tsum_comm]
  refine tsum_congr fun s => ?_
  rw [tsum_eq_single s.length fun n hn => ite_eq_right fun h => hn h.1.symm]
  simp

open Classical in
/-- The return series as a sum over words. -/
theorem tsum_words_one (L : Law G) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    ∑' s : List L.ι, (if (s.map L.g).prod = 1 then lw L w s else 0) = ENNReal.ofReal (gf L w) := by
  have h2 : ∀ n, 0 ≤ L.prob n 1 * w ^ n := fun n =>
    mul_nonneg (L.prob_nonneg n 1) (pow_nonneg h0 n)
  have h3 : Summable fun n => L.prob n 1 * w ^ n :=
    Summable.of_nonneg_of_le h2
      (fun n => mul_le_of_le_one_left (pow_nonneg h0 n) (L.prob_le_one n 1))
      (summable_geometric_of_lt_one h0 h1)
  rw [tsum_words L h0, gf, ENNReal.ofReal_tsum_of_nonneg h2 h3]
  exact tsum_congr fun n => by rw [mul_comm]

open Classical in
/-- If all words of length `n` with product `1` for the first walk have product `1` for the second,
which has the same weights, then the second walk is at least as likely to be back at time `n`. -/
theorem prob_mono {H : Type*} [Group H] {ι : Type} [Fintype ι] {w : ι → ℝ} {g : ι → G} {g' : ι → H}
    (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (n : ℕ)
    (h : ∀ s : List ι, s.length = n → (s.map g).prod = 1 → (s.map g').prod = 1) :
    (Law.mk ι w g hw hs).prob n 1 ≤ (Law.mk ι w g' hw hs).prob n 1 := by
  have h1 := tsum_length (Law.mk ι w g hw hs) zero_le_one n 1
  have h2 := tsum_length (Law.mk ι w g' hw hs) zero_le_one n 1
  rw [one_pow, one_mul] at h1 h2
  rw [← ENNReal.ofReal_le_ofReal_iff ((Law.mk ι w g' hw hs).prob_nonneg n 1), ← h1, ← h2]
  refine tsum_le_tsum fun s => ?_
  by_cases h3 : s.length = n ∧ (s.map g).prod = 1
  · exact (le_of_eq (ite_eq_left h3)).trans (le_of_eq (ite_eq_left ⟨h3.1, h s h3.1 h3.2⟩).symm)
  · exact (le_of_eq (ite_eq_right h3)).trans zero_le

end EverySpectralRadius
