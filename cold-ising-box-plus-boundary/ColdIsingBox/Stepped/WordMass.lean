/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Sum
public import ColdIsingBox.Stepped.ThetaSum
public import ColdIsingBox.Stepped.WordModel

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

/-- **A word model from the weight of the special group**: it is enough that
`exp (-β m + ∑ R, Θ_R)` of every class is at most `b` times the weight of the words over it. -/
theorem exists_wordModel {k : ℕ} (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ), 384 ≤ H →
      8 * (k + 1) * Q.card ≤ H →
      ∀ keys : Finset ((Cell k → Col) × Finset (Cell k → Col)),
      (∀ κ ∈ keys, Env g Q H L M Rm κ.1 κ.2) →
      ∀ V₀ : (Cell k → Col) × Finset (Cell k → Col) → Finset (Site (k + 1)),
      (∀ κ ∈ keys, V₀ κ ∈ stepClass g Q H M κ.1 κ.2 ∧ stdGroups g (V₀ κ) = ∅) →
      ∀ (A : Type) [Fintype A] [DecidableEq A] (W : Words.Kinds A)
        (key : List (Bool ⊕ A) → (Cell k → Col) × Finset (Cell k → Col))
        (rho : List (Bool ⊕ A) → ℝ) (b : ℝ), 0 ≤ b → (∀ w ∈ W.full, key w ∈ keys) →
        (∀ w ∈ W.full, 0 ≤ rho w) →
        (∀ κ ∈ keys,
          Real.exp (-β * ((cost (ground g) (cylinder Q H H) (V₀ κ) : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ rangeC g Q H M κ.1 κ.2, Theta g Q H M β κ.1 κ.2 R) ≤
            b * ∑ x : ↥W.full, (if key x.1 = κ then W.wwt x.1 * rho x.1 else 0)) →
        Nonempty (WordModel W keys (fun κ ↦ ∑ U ∈ stepClass g Q H M κ.1 κ.2,
          Bubbles.massOf β (ground g) (cylinder Q H H) U)) := by
  obtain ⟨β₀, h⟩ := exists_class_mass_le (k := k) hk
  refine ⟨β₀, fun β hβ g Q H L M Rm hH hQ keys env V₀ hV₀ A _ _ W key rho b hb hkey hrho hw ↦ ?_⟩
  have hs : 0 ≤ InterfaceWeight.scale β (ground g) (cylinder Q H H) := by
    unfold InterfaceWeight.scale
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (InterfaceWeight.Z_pos _).le)
      (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  obtain ⟨C, hC⟩ : ∃ C, C = InterfaceWeight.scale β (ground g) (cylinder Q H H) * Real.exp 1 *
      max (constC (k := k) Q H M β) 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ mul_nonneg (mul_nonneg hs (Real.exp_pos _).le) (le_max_right _ _)
  refine ⟨⟨key, rho, C * b, mul_nonneg hC0 hb, hkey, hrho, fun κ hκ ↦ ?_⟩⟩
  refine (h β hβ g Q H L M Rm κ.1 κ.2 (env κ hκ) hH hQ (V₀ κ) (hV₀ κ hκ).1
    (hV₀ κ hκ).2).trans ?_
  rw [mul_assoc C]
  refine mul_le_mul ?_ (by convert hw κ hκ) (Real.exp_pos _).le hC0
  rw [hC]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hs (Real.exp_pos _).le)

end ColdIsing.Stepped
