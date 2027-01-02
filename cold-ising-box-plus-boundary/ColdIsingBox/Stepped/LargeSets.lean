/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Lower

/-!
# The large sets carry almost nothing (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {rm N₀ ρ₀ : ℕ} {S : Finset (Finset (Cell 2))} {b : Cell 2 → Col}

/-- **Large sets.**  A function bounded by the relevance weight `e^{-c|R|/2} n_R`, summed over
sets of more than `ρ₀` cells, is smaller by the factor `e^{-cρ₀/4}` than the load. -/
theorem sum_large_sets_le {c : ℝ} (hc : 20 ≤ c) (hb : ∀ x, IsColumn (b x))
    (linked : ∀ R ∈ S, FootLinked R) (large : ∀ R ∈ S, ρ₀ < R.card)
    (f : Finset (Cell 2) → ℝ)
    (hf : ∀ R ∈ S, |f R| ≤ Real.exp (-(c / 2) * R.card) * nR rm N₀ b R)
    (Pl : Finset (Plaq 2)) (hP : ∀ R ∈ S, ∀ q ∈ relPlaq rm R b, q ∈ Pl) {B : ℕ}
    (hB : ∀ u, Groups.plaqs b u ≤ B) (U : Finset (Cell 2))
    (hU : ∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs b), p.1 ∈ U) :
    ∑ R ∈ S, |f R| ≤ Real.exp (-(c / 4) * ρ₀) * (Real.exp (-(c / 4)) *
      (2 * (2 * rm + 5) ^ 2 * Pl.card + 98 * ∑ u ∈ U, (Groups.plaqs b u : ℝ))) := by
  have reach := sum_relevance_reach (rm := rm) (N₀ := N₀) hc hb linked Pl hP hB U hU
  refine le_trans ?_ (mul_le_mul_of_nonneg_left reach (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun R hR ↦ (hf R hR).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  have size : (ρ₀ : ℝ) ≤ R.card := by exact_mod_cast (large R hR).le
  have := mul_le_mul_of_nonneg_left size (show 0 ≤ c / 4 by linarith)
  linarith

end ColdIsing.Stepped
