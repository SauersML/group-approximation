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

/-- A distance which is short by a constant `K` is paid for by a larger mass. -/
theorem cellTerm_shift_le {M d d' K : ℝ} (M1 : 1 ≤ M) (dpos : 0 ≤ d) (d0 : 0 ≤ d')
    (K0 : 0 ≤ K) (low : d - K ≤ d') :
    cellTerm M d' ≤ Real.exp (K / 4) * cellTerm ((1 + K / 4) ^ 2 * M) d := by
  have M0 : 0 ≤ M := le_trans zero_le_one M1
  have grow : M ≤ (1 + K / 4) ^ 2 * M :=
    le_mul_of_one_le_left M0 (one_le_pow₀ (by linarith))
  have one : (1 : ℝ) ≤ Real.exp (K / 4) := Real.one_le_exp (by linarith)
  have nn : (0 : ℝ) ≤ (if d ^ 2 / 16 ≤ (1 + K / 4) ^ 2 * M then 1 else 0) := by
    split_ifs <;> norm_num
  have main : Real.exp (-d' / 4) + (if d' ^ 2 / 16 ≤ M then (1 : ℝ) else 0) ≤
      Real.exp (K / 4) *
        (Real.exp (-d / 4) + if d ^ 2 / 16 ≤ (1 + K / 4) ^ 2 * M then 1 else 0) := by
    rw [mul_add, ← Real.exp_add]
    refine add_le_add (Real.exp_le_exp.2 (by linarith)) ?_
    by_cases h : d' ^ 2 / 16 ≤ M
    · have root : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 M1
      have sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt M0
      have d4 : d' ≤ 4 * Real.sqrt M := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, sq]
        linarith
      have dd : d ≤ (1 + K / 4) * (4 * Real.sqrt M) := by
        have := mul_le_mul_of_nonneg_left root K0
        nlinarith
      have sq2 : d ^ 2 ≤ ((1 + K / 4) * (4 * Real.sqrt M)) ^ 2 := pow_le_pow_left₀ dpos dd 2
      rw [mul_pow, mul_pow, sq] at sq2
      rw [if_pos h, if_pos (by linarith), mul_one]
      exact one
    · rw [if_neg h]
      exact mul_nonneg (Real.exp_pos _).le nn
  unfold cellTerm
  have e : Real.exp (K / 4) * ((1 + K / 4) ^ 2 * M *
      (Real.exp (-d / 4) + if d ^ 2 / 16 ≤ (1 + K / 4) ^ 2 * M then 1 else 0)) =
      (1 + K / 4) ^ 2 * M * (Real.exp (K / 4) *
        (Real.exp (-d / 4) + if d ^ 2 / 16 ≤ (1 + K / 4) ^ 2 * M then 1 else 0)) := by ring
  rw [e]
  refine mul_le_mul grow main (add_nonneg (Real.exp_pos _).le ?_) (le_trans M0 grow)
  split_ifs <;> norm_num

/-- **Plaquettes by cells.**  If every plaquette `q` lies over the cell `f q`, no farther from the
boundary than `d q + K`, and a cell carries at most `n u` plaquettes, then the plaquette terms
are cell terms. -/
theorem sum_plaq_le_sum_cells {P ι : Type*} [DecidableEq ι] (Pl : Finset P) (f : P → ι)
    (d : P → ℝ) (dist n : ι → ℝ) {K : ℝ} (low : ∀ q ∈ Pl, dist (f q) - K ≤ d q)
    (few : ∀ u ∈ Pl.image f, ((Pl.filter fun q ↦ f q = u).card : ℝ) ≤ n u) :
    ∑ q ∈ Pl, Real.exp (-(d q) / 4) ≤
      Real.exp (K / 4) * ∑ u ∈ Pl.image f, cellTerm (n u) (dist u) := by
  rw [← sum_fiberwise_of_maps_to (fun q hq ↦ mem_image_of_mem f hq), mul_sum]
  refine sum_le_sum fun u hu ↦ ?_
  have n0 : 0 ≤ n u := le_trans (Nat.cast_nonneg _) (few u hu)
  have each : ∀ q ∈ Pl.filter (fun q ↦ f q = u),
      Real.exp (-(d q) / 4) ≤ Real.exp (K / 4) * Real.exp (-(dist u) / 4) := by
    intro q hq
    obtain ⟨hq, e⟩ := mem_filter.1 hq
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := low q hq
    rw [e] at this
    linarith
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have one := mul_le_mul_of_nonneg_right (few u hu)
    (mul_nonneg (Real.exp_pos (K / 4)).le (Real.exp_pos (-(dist u) / 4)).le)
  refine one.trans ?_
  unfold cellTerm
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ n0) (Real.exp_pos _).le
  exact le_add_of_nonneg_right (by split_ifs <;> norm_num)

end ColdIsing.Stepped
