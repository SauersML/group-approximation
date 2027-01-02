/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaMirror
public import ColdIsingBox.Stepped.WordLower
public import ColdIsingBox.Stepped.ThetaBox
public import ColdIsingBox.Stepped.FarRel

/-!
# The mean version: The sum of the differences between `Θ` and `Θ♭` (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

/-- **The differences between `Θ` in the box of the field and `Θ♭`** are paid for by the
plaquettes and large cells, with a loss exponentially small in their distance to the boundary. -/
theorem sum_theta_mean_le {c : ℝ} (hc : 160 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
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
      ∀ (dP : Plaq 2 → ℕ), (∀ R ∈ S, ∀ q ∈ relPlaq r R a, dP q ≤ R.card + (r + 1) + D R) →
      ∀ (dU : Cell 2 → ℕ), (∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs a),
        dU p.1 ≤ R.card + (2 * Nat.sqrt (Groups.plaqs a p.1) + 2) + D R) →
      ∑ R ∈ S, |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| ≤
        2 * ((∑ q ∈ Pl, 2 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (-(c / 16) * ((dP q : ℝ) - (r + 1 : ℕ)))) +
          ∑ u ∈ U, 2 * (2 * ((2 * Nat.sqrt (Groups.plaqs a u) + 2 : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (-(c / 32) * ((dU u : ℝ) -
              (2 * Nat.sqrt (Groups.plaqs a u) + 2 : ℕ)))) := by
  obtain ⟨β₀, h⟩ := abs_thetas_sub_thMean_le (c := c) (by linarith)
  obtain ⟨β₁, hbox⟩ := abs_thetas_le (c := c) (by linarith)
  obtain ⟨β₂, hflat⟩ := abs_thMean_le (c := c) (by linarith)
  refine ⟨max (max β₀ (4 * c)) (max β₁ β₂), fun β hβ Q₀ Q H L M Rm r N₀ s σ a g S good env room hr linked boxes
    D far Pl hP U hU dP hdP dU hdU ↦ ?_⟩
  have h₁ : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have h₂ : 4 * c ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have h₃ : β₁ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h₄ : β₂ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have each : ∀ R ∈ S,
      |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| ≤
        2 * (Real.exp (-(c / 2 / 4) * R.card) * Real.exp (-(β * D R / 64)) * nR r N₀ a R) := by
    intro R hR
    rcases Nat.eq_zero_or_pos (D R) with zero | pos
    · have one := hbox β h₃ g Q H L M Rm _ _ env room r N₀ hr R
      rw [relevance_eq_nR ⟨good.near.column, good.near.finite⟩ good.few] at one
      have two := hflat β h₄ Q₀ H L M s σ a good r N₀ hr R
      rw [zero, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have e : Real.exp (-(c / 2) * R.card) ≤ Real.exp (-(c / 2 / 4) * R.card) := by
        refine Real.exp_le_exp.2 ?_
        have : (0 : ℝ) ≤ c * R.card := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        linarith
      have m := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (nR r N₀ a R))
      refine (abs_sub _ _).trans ((add_le_add one two).trans ?_)
      linarith
    obtain ⟨ne, ha, ⟨Q₁, Rm₁, env₁, room₁, sub₁, hQ₁⟩, Q₂, Rm₂, env₂, room₂, sub₂, hQ₂⟩ :=
      boxes R hR
    have one := h β h₁ Q₀ Q Q₁ Q₂ H L M Rm Rm₁ Rm₂ r N₀ s σ a g R (D R) good env room env₁
      room₁ sub₁ env₂ room₂ sub₂ hQ₁ hQ₂ ha ne hr pos (far R hR)
    rw [relevance_eq_nR ⟨good.near.column, good.near.finite⟩ good.few] at one
    have e : -(c / 2 / 4) = -(c / 8) := by ring
    rw [e, mul_right_comm]
    have le : Real.exp (-(c / 8) * R.card) * nR r N₀ a R * Real.exp (-(β * D R / 32)) ≤
        Real.exp (-(c / 8) * R.card) * nR r N₀ a R * Real.exp (-(β * D R / 64)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : (0 : ℝ) ≤ β * D R := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    refine one.trans (le.trans (le_mul_of_one_le_left (by positivity) one_le_two))
  have main := sum_far_nR (c := c / 2) (β := β) (by linarith) (by linarith) r N₀ S a linked D
    Pl hP U hU dP hdP dU hdU
  have e1 : -(c / 2 / 8) = -(c / 16) := by ring
  have e2 : -(c / 2 / 16) = -(c / 32) := by ring
  rw [e1, e2] at main
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left main zero_le_two

end ColdIsing.Stepped
