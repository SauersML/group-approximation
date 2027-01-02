/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.WordMass

/-!
# The mass of a class from below (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

/-- **The mass of a class** is at least a common constant times the weight of its special group.
Together with `exists_class_mass_le` it determines the mass up to the factor `e ^ 2`. -/
theorem exists_class_mass_ge {k : ℕ} (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → 384 ≤ H → 8 * (k + 1) * Q.card ≤ H →
      ∀ V₀ ∈ stepClass g Q H M b₀ S, stdGroups g V₀ = ∅ →
        InterfaceWeight.scale β (ground g) (cylinder Q H H) * Real.exp (-1) *
              constC (k := k) Q H M β *
            Real.exp (-β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ rangeC g Q H M b₀ S, Theta g Q H M β b₀ S R) ≤
          ∑ U ∈ stepClass g Q H M b₀ S, Bubbles.massOf β (ground g) (cylinder Q H H) U := by
  obtain ⟨β₁, h⟩ := exists_theta (k := k) hk le_rfl
  refine ⟨max β₁ (24 * ((k + 1 : ℕ) : ℝ) + 1), fun β hβ g Q H L M Rm b₀ S env hH hQ V₀ hV₀ e₀ ↦ ?_⟩
  obtain ⟨-, hsum, -⟩ := h β ((le_max_left _ _).trans hβ) g Q H L M Rm b₀ S env
  refine le_trans (le_of_eq ?_) (sum_le_sum fun U _ ↦
    (true_mass_near hk env.data ((le_max_right _ _).trans hβ) hH hQ U).2)
  rw [← mul_sum, hsum V₀ hV₀ e₀, ← mul_assoc]

end ColdIsing.Stepped
