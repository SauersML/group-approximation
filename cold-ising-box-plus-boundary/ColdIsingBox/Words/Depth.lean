/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.CellCost
public import ColdIsingBox.Words.Replace
public import ColdIsingBox.Words.Typical

/-!
# The depth of the letters of a word in a square

A word is read as a path in the square `[1, L]²` which goes right and down.  The first half is
read from the start, near the left and top sides; the second half from the end, near the bottom
and right sides.  A letter after the longest fast beginning is as deep behind the near sides as
an eighth of its time, and far behind the far sides.  So the cell terms of the letters add up to
the cost of the word.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Words

open Finset

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Kinds A)

theorem cellTerm_max_min {M x y c : ℝ} (M0 : 0 ≤ M) :
    cellTerm M (max 0 (min x y - c)) ≤ cellTerm M (max 0 (x - c)) + cellTerm M (max 0 (y - c)) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (cellTerm_nonneg M0)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (cellTerm_nonneg M0)

/-- A mass at a large distance costs little. -/
theorem cellTerm_far {M d l T : ℝ} (M0 : 0 ≤ M) (Ml : M ≤ 36 * l) (far : T / 64 ≤ d)
    (T0 : 0 ≤ T) (lT : 100000 * l + 100000 ≤ T) (l0 : 0 ≤ l) :
    cellTerm M d ≤ 36 * l * Real.exp (-T / 256) := by
  have no : ¬d ^ 2 / 16 ≤ M := by
    intro h
    have one : (T / 64) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) far 2
    nlinarith
  unfold cellTerm
  rw [if_neg no, add_zero]
  exact mul_le_mul Ml (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)

theorem sq_mul_exp_le {T : ℝ} (T0 : 0 ≤ T) : T ^ 2 * Real.exp (-T / 256) ≤ 131072 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ T / 256 by positivity)
  have e : Real.exp (-T / 256) = (Real.exp (T / 256))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [e, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- **The cells of one half of a word.**  `x j` and `y j` are twice the distances to the near
and to the far sides of the start of the letter `j`. -/
theorem sum_half {κ b : ℕ} (hκ₁ : 16 * b ≤ κ) (hκ₂ : 4096 * 36 ≤ κ) (good : K.Good)
    (u : List (Bool ⊕ A)) (M x y c : ℕ → ℝ) (M0 : ∀ j, 0 ≤ M j)
    (Mz : ∀ j (hj : j < u.length), M j ≤ 36 * K.sz u[j])
    (cz : ∀ j (hj : j < u.length), c j ≤ b * K.sz u[j])
    (near : ∀ j < u.length, K.lastFast u ≤ j → (K.wdur (u.take j) : ℝ) / 4 ≤ x j)
    (far : ∀ j < u.length, K.lastFast u ≤ j → (K.T : ℝ) / 16 ≤ y j)
    (short : u.length ≤ K.T) (big : 100000 * (K.l + 1) + 100000 ≤ K.T)
    (cT : 64 * b * (K.l + 1) ≤ K.T) :
    ∑ j ∈ range u.length, cellTerm (M j) (max 0 (min (x j / 2) (y j / 2) - c j)) ≤
      108 * K.cost1 κ u + 4718592 := by
  have zl : ∀ (j : ℕ) (hj : j < u.length), K.sz u[j] ≤ K.l + 1 := by
    intro j hj
    rcases u[j] with s | a
    · exact Nat.le_add_left 1 _
    · exact (good.w_le a).trans (Nat.le_succ _)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 36 * ((K.l : ℝ) + 1) * Real.exp (-(K.T : ℝ) / 256) :=
    ⟨_, rfl⟩
  have F0 : 0 ≤ F := by
    rw [hF]
    positivity
  obtain ⟨dn, hdn⟩ : ∃ dn : ℕ → ℝ,
      ∀ j, dn j = if K.lastFast u ≤ j then max 0 (x j / 2 - c j) else 0 := ⟨_, fun _ ↦ rfl⟩
  have split : ∑ j ∈ range u.length, cellTerm (M j) (max 0 (min (x j / 2) (y j / 2) - c j)) ≤
      cellSum M dn u + ∑ j ∈ range u.length, (F +
        if j < K.lastFast u then 72 * (if h : j < u.length then (K.sz u[j] : ℝ) else 0)
          else 0) := by
    unfold cellSum
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mem_range] at hj
    by_cases fast : j < K.lastFast u
    · have no : ¬K.lastFast u ≤ j := by omega
      rw [dif_pos hj, if_pos fast, hdn, if_neg no]
      have two := cellTerm_le_two (M0 j) (Mz j hj)
        (d := max 0 (min (x j / 2) (y j / 2) - c j)) (le_max_left _ _)
      have := cellTerm_nonneg (d := (0 : ℝ)) (M0 j)
      linarith
    rw [not_lt] at fast
    have no : ¬j < K.lastFast u := by omega
    rw [if_neg no, hdn, if_pos fast, add_zero]
    refine (cellTerm_max_min (M0 j)).trans (add_le_add le_rfl ?_)
    have zr : (K.sz u[j] : ℝ) ≤ (K.l : ℝ) + 1 := by exact_mod_cast zl j hj
    have T64 : (64 : ℝ) * b * ((K.l : ℝ) + 1) ≤ K.T := by exact_mod_cast cT
    have deep : (K.T : ℝ) / 64 ≤ max 0 (y j / 2 - c j) := by
      refine le_trans ?_ (le_max_right _ _)
      have one := far j hj fast
      have two := (cz j hj).trans (mul_le_mul_of_nonneg_left zr (Nat.cast_nonneg _))
      linarith
    rw [hF]
    refine cellTerm_far (M0 j) ((Mz j hj).trans (by linarith)) deep (Nat.cast_nonneg _) ?_
      (by positivity)
    exact_mod_cast big
  have one : cellSum M dn u ≤ 2 * ((36 : ℕ) : ℝ) * K.cost1 κ u := by
    refine K.cellSum_le_cost1 hκ₁ hκ₂ u M dn M0 (fun j ↦ ?_) (fun j hj ↦ ?_) fun j hj late ↦ ?_
    · rw [hdn]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    · exact_mod_cast Mz j hj
    rw [hdn, if_pos late]
    refine le_trans ?_ (le_max_right _ _)
    have n := near j hj late
    have z := cz j hj
    linarith
  have fastle : K.lastFast u ≤ u.length := Nat.findGreatest_le _
  have len : (K.head u).length = K.lastFast u := by
    unfold head
    rw [List.length_take, Nat.min_eq_left fastle]
  have heads : ∑ j ∈ range u.length,
      (if j < K.lastFast u then 72 * (if h : j < u.length then (K.sz u[j] : ℝ) else 0)
        else 0) = 72 * (K.zsum (K.head u) : ℝ) := by
    have sub : (range u.length).filter (· < K.lastFast u) = range (K.lastFast u) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    have z := K.zsum_eq_sum (K.head u)
      (fun j ↦ if h : j < u.length then (K.sz u[j] : ℝ) else 0) fun j hj ↦ by
        have l : j < u.length := by omega
        rw [dif_pos l]
        exact congrArg (fun b ↦ (K.sz b : ℝ)) (List.getElem_take (xs := u) (h := hj)).symm
    rw [len] at z
    rw [← sum_filter, sub, ← mul_sum, z]
  have tail : (u.length : ℝ) * F ≤ 36 * 131072 := by
    have T0 : (0 : ℝ) ≤ K.T := Nat.cast_nonneg _
    have lT : (K.l : ℝ) + 1 ≤ K.T := by
      have : K.l + 1 ≤ K.T := by omega
      exact_mod_cast this
    have uT : (u.length : ℝ) ≤ K.T := by exact_mod_cast short
    have m : (u.length : ℝ) * ((K.l : ℝ) + 1) ≤ K.T ^ 2 := by
      rw [sq]
      exact mul_le_mul uT lT (by positivity) T0
    have := mul_le_mul_of_nonneg_right m (Real.exp_pos (-(K.T : ℝ) / 256)).le
    have s := sq_mul_exp_le T0
    rw [hF]
    nlinarith
  have cost : 2 * (K.zsum (K.head u) : ℝ) ≤ K.cost1 κ u := by
    unfold cost1
    exact le_add_of_nonneg_right (K.costF_nonneg κ _ _)
  refine split.trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, heads]
  push_cast at one
  linarith

end Kinds

end ColdIsing.Words
