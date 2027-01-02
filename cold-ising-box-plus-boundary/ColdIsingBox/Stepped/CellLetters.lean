/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.CellCost

/-!
# The cells of one letter (P7 L16)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset
open ColdIsing.Words.Kinds (cellTerm cellTerm_nonneg)

/-- **The cells of one letter** are paid for by one term with their total mass, at any distance
which is not larger than the distances of the cells. -/
theorem sum_cells_le_cellTerm {ι : Type*} (C : Finset ι) (m dist : ι → ℝ) {d : ℝ}
    (m0 : ∀ u ∈ C, 0 ≤ m u) (d0 : 0 ≤ d) (near : ∀ u ∈ C, d ≤ dist u) :
    ∑ u ∈ C, cellTerm (m u) (dist u) ≤ cellTerm (∑ u ∈ C, m u) d := by
  have each : ∀ u ∈ C, cellTerm (m u) (dist u) ≤
      m u * (Real.exp (-d / 4) + if d ^ 2 / 16 ≤ ∑ v ∈ C, m v then 1 else 0) := by
    intro u hu
    unfold cellTerm
    refine mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.2 ?_) ?_) (m0 u hu)
    · have := near u hu
      linarith
    · by_cases h : dist u ^ 2 / 16 ≤ m u
      · have sq : d ^ 2 ≤ dist u ^ 2 := pow_le_pow_left₀ d0 (near u hu) 2
        have one : m u ≤ ∑ v ∈ C, m v := single_le_sum m0 hu
        rw [if_pos h, if_pos (by linarith)]
      · rw [if_neg h]
        split_ifs <;> norm_num
  refine (sum_le_sum each).trans (le_of_eq ?_)
  unfold cellTerm
  rw [sum_mul]

/-- The term at the smaller of two distances. -/
theorem cellTerm_min_le {M d d' : ℝ} (M0 : 0 ≤ M) :
    cellTerm M (min d d') ≤ cellTerm M d + cellTerm M d' := by
  rcases min_choice d d' with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (cellTerm_nonneg M0)
  · exact le_add_of_nonneg_left (cellTerm_nonneg M0)

/-- **The cells of a word, letter by letter.**  `C j` are the cells of the letter `j`. -/
theorem sum_cells_le_cellSum {ι : Type*} [DecidableEq ι] (n : ℕ) (C : ℕ → Finset ι)
    (m dist : ι → ℝ) (d : ℕ → ℝ) (m0 : ∀ u, 0 ≤ m u) (dist0 : ∀ u, 0 ≤ dist u)
    (d0 : ∀ j, 0 ≤ d j) (near : ∀ j < n, ∀ u ∈ C j, d j ≤ dist u) :
    ∑ u ∈ (range n).biUnion C, cellTerm (m u) (dist u) ≤
      ∑ j ∈ range n, cellTerm (∑ u ∈ C j, m u) (d j) := by
  have split : ∑ u ∈ (range n).biUnion C, cellTerm (m u) (dist u) ≤
      ∑ j ∈ range n, ∑ u ∈ C j, cellTerm (m u) (dist u) := by
    clear near d0 d
    induction n with
    | zero => simp
    | succ n ih =>
      rw [range_add_one, biUnion_insert, sum_insert notMem_range_self]
      have both := sum_union_inter (s₁ := C n) (s₂ := (range n).biUnion C)
        (f := fun u ↦ cellTerm (m u) (dist u))
      have pos : 0 ≤ ∑ u ∈ C n ∩ (range n).biUnion C, cellTerm (m u) (dist u) :=
        sum_nonneg fun u _ ↦ cellTerm_nonneg (m0 u)
      linarith
  refine split.trans (sum_le_sum fun j hj ↦ ?_)
  exact sum_cells_le_cellTerm (C j) m dist (fun u _ ↦ m0 u) (d0 j)
    fun u hu ↦ near j (mem_range.1 hj) u hu

end ColdIsing.Stepped
