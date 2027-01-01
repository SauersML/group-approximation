/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.CutWeight
public import ColdIsingBox.Stepped.Psi

/-!
# Decorations which leave short blocks carry most of the weight (P7 L13)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s t : ℤ} {a b : Cell 2 → Col} {r N₀ rm ℓ : ℕ} {D S : Finset (Finset (Cell 2))}

/-- The size of `R` if it comes near the window of length `ℓ` at `t`, else zero. -/
noncomputable def near_size (r ℓ : ℕ) (s t : ℤ) (R : Finset (Cell 2)) : ℝ :=
  if ∃ w ∈ R, t - r ≤ tm s w ∧ tm s w ≤ t + ℓ + r then R.card else 0

theorem near_size_nonneg (R : Finset (Cell 2)) : 0 ≤ near_size r ℓ s t R := by
  unfold near_size
  split_ifs
  exacts [Nat.cast_nonneg _, le_rfl]

/-- **Sparse decorations leave a clear time.**  A window with more clear times of the field than
the decorations near it can cover has a clear time of the decorated field. -/
theorem exists_clear_of_sparse (C : Finset ℤ) (hC : ∀ u ∈ C, t < u ∧ u < t + ℓ)
    (clear : ∀ u ∈ C, Clear r N₀ s a ∅ u)
    (sparse : (∑ R ∈ D, near_size r ℓ s t R) * (2 * r + 1) < C.card) :
    ∃ u, t < u ∧ u < t + ℓ ∧ Clear r N₀ s a D u := by
  by_contra none
  obtain ⟨N, hN⟩ : ∃ N, N = D.filter fun R ↦ ∃ w ∈ R, t - r ≤ tm s w ∧ tm s w ≤ t + ℓ + r :=
    ⟨_, rfl⟩
  have size : ∑ R ∈ D, near_size r ℓ s t R = ((∑ R ∈ N, R.card : ℕ) : ℝ) := by
    rw [hN, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold near_size
    split_ifs <;> rfl
  have cover : C ⊆ N.biUnion fun R ↦ R.biUnion fun w ↦ Icc (tm s w - r) (tm s w + r) := by
    intro u hu
    have no : ¬Clear r N₀ s a D u := fun c ↦ none ⟨u, (hC u hu).1, (hC u hu).2, c⟩
    rw [clear_iff_apart] at no
    have : ¬∀ R ∈ D, ∀ w ∈ R, (r : ℤ) < |tm s w - u| := fun h ↦ no ⟨clear u hu, h⟩
    push Not at this
    obtain ⟨R, hR, w, hw, close⟩ := this
    have c := abs_le.1 close
    have w1 := hC u hu
    refine mem_biUnion.2 ⟨R, ?_, mem_biUnion.2 ⟨w, hw, mem_Icc.2 ⟨by omega, by omega⟩⟩⟩
    rw [hN]
    exact mem_filter.2 ⟨hR, w, hw, by omega, by omega⟩
  have one : ∀ w : Cell 2, (Icc (tm s w - r) (tm s w + r)).card = 2 * r + 1 := by
    intro w
    rw [Int.card_Icc]
    omega
  have count : C.card ≤ (∑ R ∈ N, R.card) * (2 * r + 1) := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    rw [sum_mul]
    refine sum_le_sum fun R _ ↦ card_biUnion_le.trans (le_of_eq ?_)
    rw [sum_congr rfl fun w _ ↦ one w, sum_const, smul_eq_mul]
  rw [size] at sparse
  have : (C.card : ℝ) ≤ ((∑ R ∈ N, R.card : ℕ) : ℝ) * (2 * r + 1) := by
    exact_mod_cast count
  linarith

/-- The sum of the relevance of any linked sets is bounded by what they can reach. -/
theorem sum_relevance_reach {c : ℝ} (hc : 20 ≤ c) (hb : ∀ x, IsColumn (b x))
    (linked : ∀ R ∈ S, FootLinked R) (Pl : Finset (Plaq 2))
    (hP : ∀ R ∈ S, ∀ q ∈ relPlaq rm R b, q ∈ Pl) {B : ℕ} (hB : ∀ u, Groups.plaqs b u ≤ B)
    (U : Finset (Cell 2)) (hU : ∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs b), p.1 ∈ U) :
    ∑ R ∈ S, Real.exp (-(c / 4) * R.card) * nR rm N₀ b R ≤
      Real.exp (-(c / 4)) *
        (2 * (2 * rm + 5) ^ 2 * Pl.card + 98 * ∑ u ∈ U, (Groups.plaqs b u : ℝ)) := by
  have one := sum_exp_relPlaq_le (c := c / 2) (by linarith) hb rm S linked Pl hP
  have two := sum_exp_relBig_le (c := c / 2) (by linarith) hB N₀ S linked U hU
  have e : -(c / 2 / 2) = -(c / 4) := by ring
  rw [e] at one two
  have split : ∑ R ∈ S, Real.exp (-(c / 4) * R.card) * nR rm N₀ b R =
      (∑ R ∈ S, Real.exp (-(c / 4) * R.card) * (relPlaq rm R b).ncard) +
        ∑ R ∈ S, Real.exp (-(c / 4) * R.card) * (relBig N₀ R (Groups.plaqs b)).ncard := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold nR
    rw [Nat.cast_add, mul_add]
  rw [split]
  exact (add_le_add one two).trans_eq (by ring)

/-- A weight `exp (θ + x) − 1` with `|θ| ≤ x`. -/
theorem exp_weight_le {θ x : ℝ} (h : |θ| ≤ x) :
    0 ≤ Real.exp (θ + x) - 1 ∧ Real.exp (θ + x) - 1 ≤ 2 * x * Real.exp (2 * x) := by
  obtain ⟨lo, up⟩ := abs_le.1 h
  have x0 : 0 ≤ x := (abs_nonneg θ).trans h
  constructor
  · have := Real.one_le_exp (show 0 ≤ θ + x by linarith)
    linarith
  have a : Real.exp (θ + x) ≤ Real.exp (2 * x) := Real.exp_le_exp.2 (by linarith)
  have b := Real.add_one_le_exp (-(2 * x))
  have e : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have d := mul_le_mul_of_nonneg_right b (Real.exp_pos (2 * x)).le
  rw [e] at d
  linarith

end ColdIsing.Stepped
