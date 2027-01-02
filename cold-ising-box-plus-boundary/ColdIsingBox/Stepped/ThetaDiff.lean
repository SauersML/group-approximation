/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaBox
public import ColdIsingBox.Stepped.FarRel

/-!
# The sum of the differences between `Θ` and `Θ♭` (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

/-- **The differences between `Θ` in the box of the field and `Θ♭`** are paid for by the
plaquettes and large cells, with a loss exponentially small in their distance to the boundary. -/
theorem sum_theta_diff_le {c : ℝ} (hc : 160 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (H L M Rm r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col)
      (g : Cell 2 → ℤ) (S : Finset (Finset (Cell 2))),
      Good s σ a → Env g Q H L M Rm (rest a) (family a) → Room H (Rm + 1) →
      Nat.sqrt N₀ + 1 ≤ r → (∀ R ∈ S, FootLinked R) →
      (∀ R ∈ S, ∃ Q₁ Rm', Env g Q₁ H L M Rm' (rest a) (family a) ∧ Room H (Rm' + 1) ∧
        Q ⊆ Q₁ ∧ Q₁.image (fun x ↦ x + -corner R) = Q₀ ∧
        HasEnv Q₀ H L M fun x ↦ a (x + corner R)) →
      ∀ (D : Finset (Cell 2) → ℕ), (∀ R ∈ S, 1 ≤ D R ∧ ∀ y ∈ R, ∀ z ∉ Q, D R ≤ Groups.gap y z) →
      ∀ (Pl : Finset (Plaq 2)), (∀ R ∈ S, ∀ q ∈ relPlaq r R a, q ∈ Pl) →
      ∀ (U : Finset (Cell 2)), (∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs a), p.1 ∈ U) →
      ∀ (dP : Plaq 2 → ℕ), (∀ R ∈ S, ∀ q ∈ relPlaq r R a, dP q ≤ R.card + (r + 1) + D R) →
      ∀ (dU : Cell 2 → ℕ), (∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs a),
        dU p.1 ≤ R.card + (2 * Nat.sqrt (Groups.plaqs a p.1) + 2) + D R) →
      ∑ R ∈ S, |Thetas g Q H L M β (rest a) (family a) R - thRaw Q₀ H L M β a R| ≤
        (∑ q ∈ Pl, 2 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (-(c / 16) * ((dP q : ℝ) - (r + 1 : ℕ)))) +
          ∑ u ∈ U, 2 * (2 * ((2 * Nat.sqrt (Groups.plaqs a u) + 2 : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (-(c / 32) * ((dU u : ℝ) -
              (2 * Nat.sqrt (Groups.plaqs a u) + 2 : ℕ))) := by
  obtain ⟨β₀, h⟩ := abs_thetas_sub_thRaw_le (c := c) (by linarith)
  refine ⟨max β₀ (4 * c), fun β hβ Q₀ Q H L M Rm r N₀ s σ a g S good env room hr linked boxes
    D far Pl hP U hU dP hdP dU hdU ↦ ?_⟩
  have h₁ : β₀ ≤ β := (le_max_left _ _).trans hβ
  have h₂ : 4 * c ≤ β := (le_max_right _ _).trans hβ
  have each : ∀ R ∈ S,
      |Thetas g Q H L M β (rest a) (family a) R - thRaw Q₀ H L M β a R| ≤
        Real.exp (-(c / 2 / 4) * R.card) * Real.exp (-(β * D R / 64)) * nR r N₀ a R := by
    intro R hR
    obtain ⟨Q₁, Rm', env', room', sub, hQ, ha⟩ := boxes R hR
    have one := h β h₁ Q₀ Q Q₁ H L M Rm Rm' r N₀ s σ a g R (D R) good env room env' room' sub
      hQ ha hr (far R hR).1 (far R hR).2
    rw [relevance_eq_nR ⟨good.near.column, good.near.finite⟩ good.few] at one
    have e : -(c / 2 / 4) = -(c / 8) := by ring
    rw [e, mul_right_comm]
    refine one.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have : (0 : ℝ) ≤ β * D R := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have main := sum_far_nR (c := c / 2) (β := β) (by linarith) (by linarith) r N₀ S a linked D
    Pl hP U hU dP hdP dU hdU
  have e1 : -(c / 2 / 8) = -(c / 16) := by ring
  have e2 : -(c / 2 / 16) = -(c / 32) := by ring
  rw [e1, e2] at main
  exact (sum_le_sum each).trans main

end ColdIsing.Stepped
