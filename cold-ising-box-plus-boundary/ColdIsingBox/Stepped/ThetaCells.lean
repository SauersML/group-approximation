/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaDiffMean
public import ColdIsingBox.Words.CellCost

/-!
# The error sum in the form of the word model (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)
open ColdIsing.Words.Kinds (cellTerm)

/-- The term of a large cell of load `N` at distance `d`. -/
theorem big_cell_le {c : ℝ} (hc : 32 ≤ c) {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    2 * (2 * ((2 * Nat.sqrt N + 2 : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (-(c / 32) * (((max d (2 * Nat.sqrt N + 2) : ℕ) : ℝ) -
          (2 * Nat.sqrt N + 2 : ℕ))) ≤
      162 * Real.exp 2 * cellTerm N d := by
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt N := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by
    rw [hm]
    exact Nat.le_sqrt.2 (by omega)
  have mN : m * m ≤ N := by
    rw [hm]
    exact Nat.sqrt_le N
  rw [← hm]
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have mN' : (m : ℝ) * m ≤ N := by exact_mod_cast mN
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have front : 2 * (2 * ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ 162 * N := by
    push_cast
    have h : (2 * (2 * (m : ℝ) + 2) + 1) ^ 2 ≤ (9 * m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have gap : (0 : ℝ) ≤ ((max d (2 * m + 2) : ℕ) : ℝ) - (2 * m + 2 : ℕ) := by
    rw [sub_nonneg]
    exact_mod_cast le_max_right _ _
  unfold cellTerm
  by_cases near : (d : ℝ) ^ 2 / 16 ≤ N
  · rw [if_pos near]
    have one : Real.exp (-(c / 32) * (((max d (2 * m + 2) : ℕ) : ℝ) - (2 * m + 2 : ℕ))) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have := mul_nonneg (show (0 : ℝ) ≤ c / 32 by linarith) gap
      linarith
    have e2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    refine (mul_le_mul front one (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_one]
    have inner : (1 : ℝ) ≤ Real.exp 2 * (Real.exp (-(d : ℝ) / 4) + 1) :=
      one_le_mul_of_one_le_of_one_le e2 (by linarith [Real.exp_pos (-(d : ℝ) / 4)])
    have := mul_le_mul_of_nonneg_left inner (show (0 : ℝ) ≤ 162 * N by positivity)
    rw [mul_one] at this
    refine this.trans (le_of_eq (by ring))
  · rw [if_neg near, add_zero]
    have far : 4 * (m : ℝ) ≤ d := by
      have h : (4 * (m : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
        rw [not_le] at near
        nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _) h
    have big : (d : ℝ) ≤ ((max d (2 * m + 2) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have expo : Real.exp (-(c / 32) * (((max d (2 * m + 2) : ℕ) : ℝ) - (2 * m + 2 : ℕ))) ≤
        Real.exp 2 * Real.exp (-(d : ℝ) / 4) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have c1 : (1 : ℝ) ≤ c / 32 := by linarith
      have := le_mul_of_one_le_left gap c1
      have cast : ((2 * m + 2 : ℕ) : ℝ) = 2 * m + 2 := by push_cast; ring
      have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      rw [neg_mul]
      linarith
    refine (mul_le_mul front expo (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))

/-- The term of a plaquette at distance `d`. -/
theorem plaq_cell_le {c : ℝ} (hc : 16 ≤ c) (r d : ℕ) :
    Real.exp (-(c / 16) * (((max d (r + 1) : ℕ) : ℝ) - (r + 1 : ℕ))) ≤
      Real.exp (r + 1 : ℕ) * Real.exp (-(d : ℝ) / 4) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have gap : (0 : ℝ) ≤ ((max d (r + 1) : ℕ) : ℝ) - (r + 1 : ℕ) := by
    rw [sub_nonneg]
    exact_mod_cast le_max_right _ _
  have big : (d : ℝ) ≤ ((max d (r + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have c1 : (1 : ℝ) ≤ c / 16 := by linarith
  have := le_mul_of_one_le_left gap c1
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [neg_mul]
  linarith

/-- **The error sum over small sets** in terms of the plaquettes and large cells of the field. -/
theorem sum_theta_mean_cells {c : ℝ} (hc : 160 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (H L M Rm r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col)
      (g : Cell 2 → ℤ) (S : Finset (Finset (Cell 2))),
      Good s σ a → Env g Q H L M Rm (rest a) (family a) → Room H (Rm + 1) →
      Nat.sqrt N₀ + 1 ≤ r → (∀ R ∈ S, FootLinked R) →
      (∀ R ∈ S, R.Nonempty ∧ Envs Q₀ H L M a R ∧
        (∃ Q₁ Rm', Env g Q₁ H L M Rm' (rest a) (family a) ∧ Room H (Rm' + 1) ∧
          Q ⊆ Q₁ ∧ Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀) ∧
        ∃ Q₂ Rm'', Env g Q₂ H L M Rm'' (rest a) (family a) ∧ Room H (Rm'' + 2) ∧ Q ⊆ Q₂ ∧
          Q₂.image mirrorCell = Q₀.image fun x ↦ x + pin Q₀ (R.image mirrorCell)) →
      ∀ (D : Finset (Cell 2) → ℕ), (∀ R ∈ S, ∀ y ∈ R, ∀ z ∉ Q, D R ≤ Groups.gap y z) →
      ∀ (Pl : Finset (Plaq 2)), (∀ R ∈ S, ∀ q ∈ relPlaq r R a, q ∈ Pl) →
      ∀ (U : Finset (Cell 2)), (∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs a), p.1 ∈ U) →
      (∀ u ∈ U, 1 ≤ Groups.plaqs a u) →
      ∀ (dP : Plaq 2 → ℕ), (∀ R ∈ S, ∀ q ∈ relPlaq r R a, dP q ≤ R.card + (r + 1) + D R) →
      ∀ (dU : Cell 2 → ℕ), (∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs a),
        dU p.1 ≤ R.card + (2 * Nat.sqrt (Groups.plaqs a p.1) + 2) + D R) →
      ∑ R ∈ S, |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| ≤
        2 * ((∑ q ∈ Pl, 2 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 2 *
            (Real.exp (r + 1 : ℕ) * Real.exp (-(dP q : ℝ) / 4))) +
          ∑ u ∈ U, 162 * Real.exp 2 * cellTerm (Groups.plaqs a u) (dU u)) := by
  obtain ⟨β₀, h⟩ := sum_theta_mean_le hc
  refine ⟨β₀, fun β hβ Q₀ Q H L M Rm r N₀ s σ a g S good env room hr linked boxes D far Pl hP U hU
    load dP hdP dU hdU ↦ ?_⟩
  have main := h β hβ Q₀ Q H L M Rm r N₀ s σ a g S good env room hr linked boxes D far Pl hP U hU
    (fun q ↦ max (dP q) (r + 1))
    (fun R hR q hq ↦ max_le (hdP R hR q hq) (by omega))
    (fun u ↦ max (dU u) (2 * Nat.sqrt (Groups.plaqs a u) + 2))
    (fun R hR p hp ↦ max_le (hdU R hR p hp) (by omega))
  refine main.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
  · exact sum_le_sum fun q _ ↦
      mul_le_mul_of_nonneg_left (plaq_cell_le (by linarith) r (dP q)) (by positivity)
  · exact sum_le_sum fun u hu ↦ big_cell_le (by linarith) (load u hu) (dU u)

end ColdIsing.Stepped
