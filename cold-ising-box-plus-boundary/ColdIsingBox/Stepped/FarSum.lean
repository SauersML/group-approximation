/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Psi

/-!
# Sets which pass near a cell and go far (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

/-- **The linked sets near `u` which need length or distance `d - ρ`** have an exponentially small
total weight.  Here `D R` is the distance of `R` to the boundary. -/
theorem sum_far_le {c β : ℝ} (hc : 40 ≤ c) (hβ : 8 * c ≤ β) (u : Site 2) (ρ d : ℕ)
    (S : Finset (Finset (Site 2))) (D : Finset (Site 2) → ℕ)
    (near : ∀ R ∈ S, FootLinked R ∧ ∃ w ∈ R, Groups.gap u w ≤ ρ)
    (far : ∀ R ∈ S, d ≤ R.card + ρ + D R) :
    ∑ R ∈ S, Real.exp (-(c / 4) * R.card) * Real.exp (-(β * D R / 64)) ≤
      2 * (2 * ρ + 1) ^ 2 * Real.exp (-(c / 8) * ((d : ℝ) - ρ)) := by
  have linked : ∀ R ∈ S, FootLinked R ∧ ∃ w ∈ Groups.cube u ρ, w ∈ R := by
    intro R hR
    obtain ⟨l, w, hw, g⟩ := near R hR
    exact ⟨l, w, Groups.mem_cube.2 g, hw⟩
  have one := sum_exp_linked_le (c := c / 4) (by linarith) (Groups.cube u ρ) S linked
  have e : -(c / 4 / 2) = -(c / 8) := by ring
  rw [e, Groups.card_cube] at one
  have term : ∀ R ∈ S, Real.exp (-(c / 4) * R.card) * Real.exp (-(β * D R / 64)) ≤
      Real.exp (-(c / 8) * ((d : ℝ) - ρ)) * Real.exp (-(c / 8) * R.card) := by
    intro R hR
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have f : (d : ℝ) ≤ R.card + ρ + D R := by exact_mod_cast far R hR
    have DR : (0 : ℝ) ≤ D R := Nat.cast_nonneg _
    have c0 : (0 : ℝ) ≤ c := by linarith
    have one' := mul_le_mul_of_nonneg_right hβ DR
    have two' := mul_le_mul_of_nonneg_left f c0
    nlinarith
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left one (Real.exp_pos _).le).trans ?_
  have small : Real.exp (-(c / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have nn : (0 : ℝ) ≤ 2 * (((2 * ρ + 1) ^ 2 : ℕ) : ℝ) := by positivity
  have := mul_le_of_le_one_right nn small
  refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans (le_of_eq ?_)
  push_cast
  ring

end ColdIsing.Stepped
