/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Sum
public import ColdIsingBox.Stepped.ThetaSum

/-!
# The mass of a class against the weight of its special group

The mass of a class (base and special group) under the true law is at most a constant, the same for
all classes, times `exp (-β m + ∑ R, Θ_R)`, where `m` is the energy of the interface of the class
without standard groups.  So `WordModel.mass_le` is a statement about this weight of the special
group alone.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

/-- **The mass of a class** is at most a common constant times the weight of its special group. -/
theorem exists_class_mass_le {k : ℕ} (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → 384 ≤ H → 8 * (k + 1) * Q.card ≤ H →
      ∀ V₀ ∈ stepClass g Q H M b₀ S, stdGroups g V₀ = ∅ →
        ∑ U ∈ stepClass g Q H M b₀ S, Bubbles.massOf β (ground g) (cylinder Q H H) U ≤
          InterfaceWeight.scale β (ground g) (cylinder Q H H) * Real.exp 1 *
              constC (k := k) Q H M β *
            Real.exp (-β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ rangeC g Q H M b₀ S, Theta g Q H M β b₀ S R) := by
  obtain ⟨β₁, h⟩ := exists_theta (k := k) hk le_rfl
  refine ⟨max β₁ (24 * ((k + 1 : ℕ) : ℝ) + 1), fun β hβ g Q H L M Rm b₀ S env hH hQ V₀ hV₀ e₀ ↦ ?_⟩
  obtain ⟨-, hsum, -⟩ := h β ((le_max_left _ _).trans hβ) g Q H L M Rm b₀ S env
  refine (sum_le_sum fun U _ ↦
    (true_mass_near hk env.data ((le_max_right _ _).trans hβ) hH hQ U).1).trans (le_of_eq ?_)
  rw [← mul_sum, hsum V₀ hV₀ e₀, ← mul_assoc]

end ColdIsing.Stepped
