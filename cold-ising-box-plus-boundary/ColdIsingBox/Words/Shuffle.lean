/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Arrangements under exchanges of adjacent letters

Part (a) of Lemma 5 of the paper on surfaces, without the condition on the ends: the variance of a
function of a uniformly random arrangement of `n` letters is at most a power of `n` times the sum of
the mean squared changes under the exchanges of adjacent letters.
-/

@[expose] public section

set_option autoImplicit false

open Finset Equiv

namespace ColdIsing.Words

variable {n : ℕ}

/-- The sum of the squared changes of `f` under the exchange of the places `i` and `j`. -/
noncomputable def change (f : Perm (Fin n) → ℝ) (ρ : Perm (Fin n)) : ℝ :=
  ∑ σ, (f σ - f (σ * ρ)) ^ 2

theorem change_nonneg (f : Perm (Fin n) → ℝ) (ρ : Perm (Fin n)) : 0 ≤ change f ρ :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem change_one (f : Perm (Fin n) → ℝ) : change f 1 = 0 := by
  simp [change]

/-- Changes along a product of two permutations. -/
theorem change_mul (f : Perm (Fin n) → ℝ) (ρ τ : Perm (Fin n)) :
    change f (ρ * τ) ≤ 2 * change f ρ + 2 * change f τ := by
  have h : ∑ σ, (f (σ * ρ) - f (σ * ρ * τ)) ^ 2 = change f τ :=
    Equiv.sum_comp (Equiv.mulRight ρ) fun σ ↦ (f σ - f (σ * τ)) ^ 2
  unfold change at h ⊢
  rw [← h, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun σ _ ↦ ?_
  rw [← mul_assoc]
  nlinarith [sq_nonneg (f σ - f (σ * ρ) - (f (σ * ρ) - f (σ * ρ * τ)))]

/-- Changes along a list of permutations with bounded changes grow with the square of the
length. -/
theorem change_prod (f : Perm (Fin n) → ℝ) {B : ℝ} (l : List (Perm (Fin n)))
    (h : ∀ ρ ∈ l, change f ρ ≤ B) : change f l.prod ≤ (l.length : ℝ) ^ 2 * B := by
  induction l with
  | nil => simp [change_one]
  | cons ρ l ih =>
    have h1 : change f ρ ≤ B := h ρ List.mem_cons_self
    have h2 := ih fun τ hτ ↦ h τ (List.mem_cons_of_mem _ hτ)
    rcases eq_or_ne l [] with rfl | hl
    · simpa using h1
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (l.length : ℝ) := ⟨_, rfl⟩
    have hm0 : 0 < m := by
      rw [hm]
      exact_mod_cast List.length_pos_iff.2 hl
    have hs : ∑ σ, (f (σ * ρ) - f (σ * ρ * l.prod)) ^ 2 = change f l.prod :=
      Equiv.sum_comp (Equiv.mulRight ρ) fun σ ↦ (f σ - f (σ * l.prod)) ^ 2
    have hpt : ∀ a c : ℝ, (a + c) ^ 2 ≤ (m + 1) * a ^ 2 + (m + 1) / m * c ^ 2 := by
      intro a c
      have key : (m + 1) * a ^ 2 + (m + 1) / m * c ^ 2 - (a + c) ^ 2 = (m * a - c) ^ 2 / m := by
        field_simp
        ring
      have : 0 ≤ (m * a - c) ^ 2 / m := div_nonneg (sq_nonneg _) hm0.le
      linarith
    have h3 : change f (ρ * l.prod) ≤ (m + 1) * change f ρ + (m + 1) / m * change f l.prod := by
      rw [← hs]
      unfold change
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun σ _ ↦ ?_
      have := hpt (f σ - f (σ * ρ)) (f (σ * ρ) - f (σ * ρ * l.prod))
      rwa [sub_add_sub_cancel, mul_assoc] at this
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ← hm]
    rw [← hm] at h2
    calc change f (ρ * l.prod)
        ≤ (m + 1) * change f ρ + (m + 1) / m * change f l.prod := h3
      _ ≤ (m + 1) * B + (m + 1) / m * (m ^ 2 * B) := by
          gcongr
      _ = (m + 1) ^ 2 * B := by
          field_simp
          ring

/-- The pairs of adjacent places. -/
def adjacent (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p ↦ (p.2 : ℕ) = p.1 + 1

/-- The exchange of two places is a product of at most twice their distance of exchanges of
adjacent places. -/
theorem swap_eq_prod (d : ℕ) : ∀ i j : Fin n, (j : ℕ) = i + d →
    ∃ l : List (Perm (Fin n)), l.length ≤ 2 * d ∧ l.prod = swap i j ∧
      ∀ ρ ∈ l, ∃ p ∈ adjacent n, ρ = swap p.1 p.2 := by
  induction d with
  | zero =>
    intro i j h
    have e : j = i := Fin.ext (by omega)
    refine ⟨[], by simp, ?_, by simp⟩
    rw [e, swap_self]
    rfl
  | succ d ih =>
    intro i j h
    have hj := j.isLt
    obtain ⟨k, hk⟩ : ∃ k : Fin n, (k : ℕ) = i + d := ⟨⟨i + d, by omega⟩, rfl⟩
    have hadj : (k, j) ∈ adjacent n := by
      rw [adjacent, mem_filter]
      exact ⟨mem_univ _, by dsimp only; omega⟩
    have hsw : ∃ p ∈ adjacent n, swap k j = swap p.1 p.2 := ⟨_, hadj, rfl⟩
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have e : k = i := Fin.ext (by omega)
      refine ⟨[swap k j], by simp; omega, by rw [e]; simp, fun ρ hρ ↦ ?_⟩
      rw [List.mem_singleton.1 hρ]
      exact hsw
    obtain ⟨l, hl, hp, hm⟩ := ih i k hk
    refine ⟨swap k j :: l ++ [swap k j], by simp; omega, ?_, fun ρ hρ ↦ ?_⟩
    · have hik : i ≠ k := fun e ↦ by
        have := congrArg Fin.val e
        omega
      have hij : i ≠ j := fun e ↦ by
        have := congrArg Fin.val e
        omega
      rw [List.prod_append, List.prod_cons, List.prod_singleton, hp]
      have e := swap_mul_swap_mul_swap (x := j) (y := k) (z := i) hik.symm.symm hij
      rw [swap_comm k j, swap_comm i k]
      rw [swap_comm i j]
      exact e
    · rcases List.mem_append.1 hρ with h' | h'
      · rcases List.mem_cons.1 h' with rfl | h''
        · exact hsw
        · exact hm ρ h''
      · rw [List.mem_singleton.1 h']
        exact hsw

/-- A permutation is a product of at most as many exchanges as it moves places. -/
theorem perm_eq_prod (m : ℕ) : ∀ ρ : Perm (Fin n), ρ.support.card = m →
    ∃ l : List (Perm (Fin n)), l.length ≤ m ∧ l.prod = ρ ∧ ∀ τ ∈ l, ∃ i j, τ = swap i j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ρ hρ
    by_cases h1 : ρ = 1
    · exact ⟨[], by simp, by simp [h1], by simp⟩
    obtain ⟨x, hx⟩ : ∃ x, ρ x ≠ x := by
      by_contra h
      push Not at h
      exact h1 (Equiv.ext h)
    have hlt := Perm.card_support_swap_mul hx
    rw [hρ] at hlt
    obtain ⟨l, hl, hp, hm⟩ := ih _ hlt (swap x (ρ x) * ρ) rfl
    refine ⟨swap x (ρ x) :: l, by simp; omega, ?_, fun τ hτ ↦ ?_⟩
    · rw [List.prod_cons, hp, swap_mul_self_mul]
    · rcases List.mem_cons.1 hτ with rfl | h
      · exact ⟨_, _, rfl⟩
      · exact hm τ h

/-- The sum of the changes under the exchanges of adjacent places. -/
noncomputable def adjacentChange (f : Perm (Fin n) → ℝ) : ℝ :=
  ∑ p ∈ adjacent n, change f (swap p.1 p.2)

theorem change_swap_le (f : Perm (Fin n) → ℝ) (i j : Fin n) :
    change f (swap i j) ≤ (2 * n : ℝ) ^ 2 * adjacentChange f := by
  have hA : 0 ≤ adjacentChange f := sum_nonneg fun _ _ ↦ change_nonneg _ _
  wlog hij : (i : ℕ) ≤ j generalizing i j
  · rw [swap_comm]
    exact this j i (by omega)
  have hj := j.isLt
  obtain ⟨l, hl, hp, hm⟩ := swap_eq_prod ((j : ℕ) - i) i j (by omega)
  rw [← hp]
  refine le_trans (change_prod f l (B := adjacentChange f) fun ρ hρ ↦ ?_) ?_
  · obtain ⟨p, hp', rfl⟩ := hm ρ hρ
    exact single_le_sum (f := fun p : Fin n × Fin n ↦ change f (swap p.1 p.2))
      (fun _ _ ↦ change_nonneg _ _) hp'
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) hA
    have h : l.length ≤ 2 * n := by omega
    exact_mod_cast h

/-- **Arrangements.** The variance of a function of a uniformly random permutation is at most
`4 n^4` times the sum of its mean squared changes under the exchanges of adjacent places. -/
theorem variance_le_adjacent (f : Perm (Fin n) → ℝ) :
    ∑ σ, (f σ - (∑ τ, f τ) / Fintype.card (Perm (Fin n))) ^ 2 ≤
      4 * (n : ℝ) ^ 4 * adjacentChange f := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (Perm (Fin n)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ τ, f τ) / N := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  rw [← hN, ← hM]
  have hρ : ∀ ρ : Perm (Fin n), change f ρ ≤ 4 * (n : ℝ) ^ 4 * adjacentChange f := by
    intro ρ
    obtain ⟨l, hl, hp, hm⟩ := perm_eq_prod _ ρ rfl
    have hsupp : ρ.support.card ≤ n := by
      simpa using ρ.support.card_le_univ
    have hA : 0 ≤ adjacentChange f := sum_nonneg fun _ _ ↦ change_nonneg _ _
    have h := change_prod f l (B := (2 * n : ℝ) ^ 2 * adjacentChange f) fun τ hτ ↦ by
      obtain ⟨i, j, rfl⟩ := hm τ hτ
      exact change_swap_le f i j
    rw [hp] at h
    refine h.trans ?_
    have hln : (l.length : ℝ) ≤ n := by exact_mod_cast le_trans hl hsupp
    calc (l.length : ℝ) ^ 2 * ((2 * n : ℝ) ^ 2 * adjacentChange f)
        ≤ (n : ℝ) ^ 2 * ((2 * n : ℝ) ^ 2 * adjacentChange f) := by
          gcongr
      _ = 4 * (n : ℝ) ^ 4 * adjacentChange f := by ring
  -- the variance is at most the mean squared change under a uniform second permutation
  have hvar : ∀ σ, (f σ - M) ^ 2 ≤ (∑ τ, (f σ - f τ) ^ 2) / N := by
    intro σ
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Perm (Fin n))))
      (f := fun τ ↦ f σ - f τ)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN] at h
    have e : N * f σ - ∑ τ, f τ = N * (f σ - M) := by
      rw [hM]
      field_simp
    rw [e, mul_pow, sq N, mul_assoc] at h
    rw [le_div_iff₀ hN0, mul_comm]
    exact le_of_mul_le_mul_left h hN0
  have htot : ∑ σ, ∑ τ, (f σ - f τ) ^ 2 = ∑ ρ, change f ρ := by
    unfold change
    rw [sum_comm (f := fun ρ σ ↦ (f σ - f (σ * ρ)) ^ 2)]
    refine sum_congr rfl fun σ _ ↦ ?_
    exact (Equiv.sum_comp (Equiv.mulLeft σ) fun τ ↦ (f σ - f τ) ^ 2).symm
  calc ∑ σ, (f σ - M) ^ 2 ≤ ∑ σ, (∑ τ, (f σ - f τ) ^ 2) / N := sum_le_sum fun σ _ ↦ hvar σ
    _ = (∑ ρ, change f ρ) / N := by rw [← sum_div, htot]
    _ ≤ (∑ _ρ : Perm (Fin n), 4 * (n : ℝ) ^ 4 * adjacentChange f) / N := by
        gcongr with ρ
        exact hρ ρ
    _ = 4 * (n : ℝ) ^ 4 * adjacentChange f := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hN]
        field_simp

end ColdIsing.Words
