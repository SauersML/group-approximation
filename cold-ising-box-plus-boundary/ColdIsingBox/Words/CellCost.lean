/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Typical

/-!
# From the cells of the step group to the cost of the word

The bound on `log rho` (estimate (10) of the paper) is a sum over the cells of the step group of
`(1 + N) (exp (-d / 4) + 1_{d² / 16 ≤ N})`, where `d` is the distance of the cell from the
complement of the square.  Here the cells are collected letter by letter: a letter `x` that begins
at the time `τ` carries a total mass `M ≤ a |x|`, at a distance `d` from the complement.  Beyond the
longest fast beginning of the word the distance is at least `τ / 8 - b |x|`.  Then the sum is at
most `2 a` times the cost `Kinds.cost1` (`Kinds.cellSum_le_cost1`), for `κ` large; this is what
`hup` and `hlow` of `Kinds.variance_regular_le` need.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Words

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Kinds A)

/-- The term of a mass `M` at distance `d` from the complement of the square. -/
noncomputable def cellTerm (M d : ℝ) : ℝ :=
  M * (Real.exp (-d / 4) + if d ^ 2 / 16 ≤ M then 1 else 0)

theorem cellTerm_nonneg {M d : ℝ} (M0 : 0 ≤ M) : 0 ≤ cellTerm M d :=
  mul_nonneg M0 (add_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num))

theorem cellTerm_le_two {M d z : ℝ} (M0 : 0 ≤ M) (Mz : M ≤ z) (d0 : 0 ≤ d) :
    cellTerm M d ≤ 2 * z := by
  have e : Real.exp (-d / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have i : (if d ^ 2 / 16 ≤ M then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  unfold cellTerm
  rw [mul_comm 2]
  exact mul_le_mul Mz (by linarith)
    (add_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)) (M0.trans Mz)

/-- **One letter** beyond the longest fast beginning. -/
theorem cellTerm_le_gfac {a b κ τ z : ℕ} (hκ₁ : 16 * b ≤ κ) (hκ₂ : 4096 * a ≤ κ) {M d : ℝ}
    (M0 : 0 ≤ M) (Mz : M ≤ a * z) (d0 : 0 ≤ d) (dτ : (τ : ℝ) / 8 - b * z ≤ d) :
    cellTerm M d ≤ 2 * a * (z * gfac κ τ z) := by
  have az : (0 : ℝ) ≤ a * z := M0.trans Mz
  by_cases c : τ ≤ κ * z
  · have one : 1 ≤ gfac κ τ z := by
      unfold gfac
      rw [if_pos c]
      linarith [Real.exp_pos (-(τ : ℝ) / 64)]
    refine (cellTerm_le_two M0 Mz d0).trans ?_
    have := le_mul_of_one_le_right az one
    nlinarith
  · have far : (τ : ℝ) / 16 ≤ d := by
      have h₁ : 16 * b * z ≤ τ := (Nat.mul_le_mul_right z hκ₁).trans (by omega)
      have h₂ : (16 : ℝ) * b * z ≤ τ := by exact_mod_cast h₁
      linarith
    have big : ¬d ^ 2 / 16 ≤ M := by
      intro h
      have τ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
      have sq : ((τ : ℝ) / 16) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) far 2
      have h₁ : (τ : ℝ) ^ 2 ≤ 4096 * a * z := by nlinarith
      have h₂ : τ ^ 2 ≤ 4096 * a * z := by exact_mod_cast h₁
      have h₃ : τ ^ 2 ≤ κ * z := h₂.trans (Nat.mul_le_mul_right z hκ₂)
      have h₄ : τ ≤ τ ^ 2 := Nat.le_self_pow two_ne_zero τ
      omega
    have e : Real.exp (-d / 4) ≤ Real.exp (-(τ : ℝ) / 64) :=
      Real.exp_le_exp.2 (by linarith)
    unfold cellTerm gfac
    rw [if_neg big, if_neg c, add_zero, add_zero]
    have h₁ := mul_le_mul Mz e (Real.exp_pos _).le az
    have h₂ : 0 ≤ (a : ℝ) * z * Real.exp (-(τ : ℝ) / 64) := mul_nonneg az (Real.exp_pos _).le
    nlinarith

/-- The sum of the terms of the letters of a word; `M j` and `d j` belong to the letter `j`. -/
noncomputable def cellSum (M d : ℕ → ℝ) (u : List (Bool ⊕ A)) : ℝ :=
  ∑ j ∈ range u.length, cellTerm (M j) (d j)

theorem zsum_eq_sum (u : List (Bool ⊕ A)) (f : ℕ → ℝ)
    (hf : ∀ j (hj : j < u.length), f j = (K.sz u[j] : ℝ)) :
    ∑ j ∈ range u.length, f j = K.zsum u := by
  induction u generalizing f with
  | nil => simp [zsum]
  | cons x u ih =>
    have e : K.zsum (x :: u) = K.sz x + K.zsum u := by simp [zsum]
    rw [List.length_cons, sum_range_succ', e, Nat.cast_add, add_comm (K.sz x : ℝ)]
    congr 1
    · refine ih (fun j ↦ f (j + 1)) fun j hj ↦ ?_
      exact hf (j + 1) (by rw [List.length_cons]; omega)
    · exact hf 0 (Nat.succ_pos _)

/-- The letters of a word that begins at the time `τ`, one by one. -/
theorem sum_le_costF (κ : ℕ) (u : List (Bool ⊕ A)) (τ : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ j (hj : j < u.length),
      f j ≤ C * ((K.sz u[j] : ℝ) * gfac κ (τ + K.wdur (u.take j)) (K.sz u[j]))) :
    ∑ j ∈ range u.length, f j ≤ C * K.costF κ τ u := by
  induction u generalizing τ f with
  | nil => simp [costF]
  | cons x u ih =>
    have e : K.costF κ τ (x :: u) =
        (K.sz x : ℝ) * gfac κ τ (K.sz x) + K.costF κ (τ + K.dur x) u := rfl
    rw [List.length_cons, sum_range_succ', e, mul_add, add_comm (C * _)]
    refine add_le_add ?_ ?_
    · refine ih (τ + K.dur x) (fun j ↦ f (j + 1)) fun j hj ↦ ?_
      have h := hf (j + 1) (by rw [List.length_cons]; omega)
      have w : K.wdur ((x :: u).take (j + 1)) = K.dur x + K.wdur (u.take j) := by simp [wdur]
      rw [w, ← add_assoc] at h
      exact h
    · have h : f 0 ≤ C * ((K.sz x : ℝ) * gfac κ (τ + K.wdur []) (K.sz x)) :=
        hf 0 (Nat.succ_pos _)
      simpa [wdur] using h

/-- **The cells of a word against its cost.**  `M j` is the mass of the cells of the letter `j`,
`d j` their distance from the complement of the square; beyond the longest fast beginning that
distance is at least `time / 8 - b * size`. -/
theorem cellSum_le_cost1 {a b κ : ℕ} (hκ₁ : 16 * b ≤ κ) (hκ₂ : 4096 * a ≤ κ)
    (u : List (Bool ⊕ A)) (M d : ℕ → ℝ) (M0 : ∀ j, 0 ≤ M j) (d0 : ∀ j, 0 ≤ d j)
    (Mz : ∀ j (hj : j < u.length), M j ≤ a * K.sz u[j])
    (far : ∀ j (hj : j < u.length), K.lastFast u ≤ j →
      (K.wdur (u.take j) : ℝ) / 8 - b * K.sz u[j] ≤ d j) :
    cellSum M d u ≤ 2 * a * K.cost1 κ u := by
  have hn : K.lastFast u ≤ u.length := Nat.findGreatest_le _
  set n := K.lastFast u with hnd
  have len : u.length = n + (u.drop n).length := by rw [List.length_drop]; omega
  have hlen : (u.take n).length = n := by rw [List.length_take]; omega
  unfold cellSum cost1 head
  rw [← hnd]
  conv_lhs => rw [len]
  rw [sum_range_add, mul_add]
  refine add_le_add ?_ ?_
  · have s : ∀ j ∈ range n, cellTerm (M j) (d j) ≤
        2 * a * (if h : j < u.length then (K.sz u[j] : ℝ) else 0) := by
      intro j hj
      have l : j < u.length := lt_of_lt_of_le (mem_range.1 hj) hn
      rw [dif_pos l]
      have := cellTerm_le_two (M0 j) (Mz j l) (d0 j)
      rwa [← mul_assoc] at this
    refine (sum_le_sum s).trans ?_
    have z : ∑ j ∈ range n, (if h : j < u.length then (K.sz u[j] : ℝ) else 0) =
        K.zsum (u.take n) := by
      have := K.zsum_eq_sum (u.take n)
        (fun j ↦ if h : j < u.length then (K.sz u[j] : ℝ) else 0) fun j hj ↦ by
          have l : j < u.length := by rw [hlen] at hj; omega
          rw [dif_pos l, List.getElem_take]
      rwa [hlen] at this
    rw [← mul_sum, z]
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have z0 : (0 : ℝ) ≤ K.zsum (u.take n) := Nat.cast_nonneg _
    nlinarith
  · refine K.sum_le_costF κ (u.drop n) (K.wdur (u.take n))
      (fun j ↦ cellTerm (M (n + j)) (d (n + j))) (2 * a) fun j hj ↦ ?_
    have l : n + j < u.length := by omega
    have e : (u.drop n)[j] = u[n + j] := List.getElem_drop ..
    have w : K.wdur (u.take n) + K.wdur ((u.drop n).take j) = K.wdur (u.take (n + j)) := by
      rw [List.take_add]
      simp [wdur]
    rw [e, w]
    exact cellTerm_le_gfac hκ₁ hκ₂ (M0 _) (Mz _ l) (d0 _) (far _ l (Nat.le_add_right _ _))

/-- **Both halves**: the cells of a word split into two parts, each read from its own end. -/
theorem cellSum_le_cost2 {a b κ : ℕ} (hκ₁ : 16 * b ≤ κ) (hκ₂ : 4096 * a ≤ κ)
    (u v : List (Bool ⊕ A)) (M d M' d' : ℕ → ℝ) (M0 : ∀ j, 0 ≤ M j) (d0 : ∀ j, 0 ≤ d j)
    (M0' : ∀ j, 0 ≤ M' j) (d0' : ∀ j, 0 ≤ d' j)
    (Mz : ∀ j (hj : j < u.length), M j ≤ a * K.sz u[j])
    (Mz' : ∀ j (hj : j < v.reverse.length), M' j ≤ a * K.sz v.reverse[j])
    (far : ∀ j (hj : j < u.length), K.lastFast u ≤ j →
      (K.wdur (u.take j) : ℝ) / 8 - b * K.sz u[j] ≤ d j)
    (far' : ∀ j (hj : j < v.reverse.length), K.lastFast v.reverse ≤ j →
      (K.wdur (v.reverse.take j) : ℝ) / 8 - b * K.sz v.reverse[j] ≤ d' j) :
    cellSum M d u + cellSum M' d' v.reverse ≤ 2 * a * K.cost2 κ u v := by
  unfold cost2
  rw [mul_add]
  exact add_le_add (K.cellSum_le_cost1 hκ₁ hκ₂ u M d M0 d0 Mz far)
    (K.cellSum_le_cost1 hκ₁ hκ₂ v.reverse M' d' M0' d0' Mz' far')

end Kinds

end ColdIsing.Words
