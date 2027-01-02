/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.CellCost

/-!
# Gathering the cells letter by letter

The error terms of the flat weights are a sum over plaquettes and large cells.  If they are
distributed over the letters of a word, the sum is at most the sum of one cell term per letter.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset
open ColdIsing.Words.Kinds (cellTerm)

theorem cellTerm_load {M N d D : ℝ} (N0 : 0 ≤ N) (NM : N ≤ M) (D0 : 0 ≤ D) (Dd : D ≤ d) :
    N * (Real.exp (-d / 4) + if d ^ 2 / 16 ≤ N then 1 else 0) ≤
      N * (Real.exp (-D / 4) + if D ^ 2 / 16 ≤ M then 1 else 0) := by
  refine mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.2 (by linarith)) ?_) N0
  split_ifs with one two two
  · exact le_rfl
  · have := pow_le_pow_left₀ D0 Dd 2
    exact absurd (show D ^ 2 / 16 ≤ M by linarith) two
  · exact zero_le_one
  · exact le_rfl

/-- **The sum over plaquettes and large cells**, gathered by letters. -/
theorem sum_gather {α β ι : Type*} [DecidableEq ι] (I : Finset ι) (Pl : Finset α)
    (U : Finset β) (f : α → ι) (g : β → ι) (hf : ∀ q ∈ Pl, f q ∈ I) (hg : ∀ u ∈ U, g u ∈ I)
    (dP : α → ℝ) (N dU : β → ℝ) (M D : ι → ℝ) (N0 : ∀ u ∈ U, 0 ≤ N u)
    (D0 : ∀ i ∈ I, 0 ≤ D i) (hdP : ∀ q ∈ Pl, D (f q) ≤ dP q) (hdU : ∀ u ∈ U, D (g u) ≤ dU u)
    (count : ∀ i ∈ I, ((Pl.filter fun q ↦ f q = i).card : ℝ) ≤ M i)
    (load : ∀ i ∈ I, ∑ u ∈ U.filter (fun u ↦ g u = i), N u ≤ M i) :
    ∑ q ∈ Pl, Real.exp (-(dP q) / 4) + ∑ u ∈ U, cellTerm (N u) (dU u) ≤
      ∑ i ∈ I, 2 * cellTerm (M i) (D i) := by
  rw [← sum_fiberwise_of_maps_to hf, ← sum_fiberwise_of_maps_to hg, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have M0 : 0 ≤ M i := (Nat.cast_nonneg _).trans (count i hi)
  have E0 : 0 ≤ Real.exp (-(D i) / 4) + if D i ^ 2 / 16 ≤ M i then (1 : ℝ) else 0 :=
    add_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)
  have one : ∑ q ∈ Pl.filter (fun q ↦ f q = i), Real.exp (-(dP q) / 4) ≤ cellTerm (M i) (D i) := by
    refine (sum_le_card_nsmul _ _ (Real.exp (-(D i) / 4)) fun q hq ↦ ?_).trans ?_
    · obtain ⟨q1, q2⟩ := mem_filter.1 hq
      have := hdP q q1
      rw [q2] at this
      exact Real.exp_le_exp.2 (by linarith)
    rw [nsmul_eq_mul]
    unfold cellTerm
    refine mul_le_mul (count i hi) (le_add_of_nonneg_right (by split_ifs <;> norm_num))
      (Real.exp_pos _).le M0
  have two : ∑ u ∈ U.filter (fun u ↦ g u = i), cellTerm (N u) (dU u) ≤ cellTerm (M i) (D i) := by
    have each : ∀ u ∈ U.filter (fun u ↦ g u = i), cellTerm (N u) (dU u) ≤
        N u * (Real.exp (-(D i) / 4) + if D i ^ 2 / 16 ≤ M i then 1 else 0) := by
      intro u hu
      obtain ⟨u1, u2⟩ := mem_filter.1 hu
      have le := hdU u u1
      rw [u2] at le
      refine cellTerm_load (N0 u u1) ?_ (D0 i hi) le
      refine le_trans (single_le_sum (fun v hv ↦ N0 v (mem_filter.1 hv).1) hu) (load i hi)
    refine (sum_le_sum each).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (load i hi) E0
  linarith

end ColdIsing.Stepped
