/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogSmall
public import ColdIsingBox.Stepped.LogTail
public import ColdIsingBox.Stepped.ThetaCells

/-!
# L10: the logarithm of a class weight with all errors paid by cells
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)
open ColdIsing.Words.Kinds (cellTerm)

/-- **L10.**  The logarithm of the weight of the class of `a` is a constant of the box, minus
`β` times the cost, plus the sum of `Θ♭` over the small relevant sets of `a`, up to errors paid
by the plaquettes and the large cells of `a`. -/
theorem exists_log_mass_cells {c : ℝ} (hc : 160 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (g : Cell 2 → ℤ) (H L M Rm r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ)
      (a : Cell 2 → Col), Good s σ a → Env g Q H L M Rm (rest a) (family a) →
      Room H (Rm + 1) → 384 ≤ H → 24 * Q.card ≤ H → Nat.sqrt N₀ + 1 ≤ r →
      ∀ V₀ ∈ stepClass g Q H M (rest a) (family a), stdGroups g V₀ = ∅ →
      ∃ 𝒦 : Finset (Finset (Site 2)), ∀ ρ₀ : ℕ,
      (∀ R ∈ smallSets r N₀ ρ₀ a 𝒦, Envs Q₀ H L M a R ∧
        (∃ Q₁ Rm', Env g Q₁ H L M Rm' (rest a) (family a) ∧ Room H (Rm' + 1) ∧
          Q ⊆ Q₁ ∧ Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀) ∧
        ∃ Q₂ Rm'', Env g Q₂ H L M Rm'' (rest a) (family a) ∧ Room H (Rm'' + 2) ∧ Q ⊆ Q₂ ∧
          Q₂.image mirrorCell = Q₀.image fun x ↦ x + pin Q₀ (R.image mirrorCell)) →
      ∀ (D : Finset (Cell 2) → ℕ), (∀ R ∈ 𝒦, ∀ y ∈ R, ∀ z ∉ Q, D R ≤ Groups.gap y z) →
      ∀ (Pl : Finset (Plaq 2)), (∀ R ∈ 𝒦, ∀ q ∈ relPlaq r R a, q ∈ Pl) →
      ∀ (U : Finset (Cell 2)), (∀ R ∈ 𝒦, ∀ p ∈ relBig N₀ R (Groups.plaqs a), p.1 ∈ U) →
      (∀ u ∈ U, 1 ≤ Groups.plaqs a u) → ∀ B : ℕ, (∀ u, Groups.plaqs a u ≤ B) →
      ∀ (dP : Plaq 2 → ℕ), (∀ R ∈ 𝒦, ∀ q ∈ relPlaq r R a, dP q ≤ R.card + (r + 1) + D R) →
      ∀ (dU : Cell 2 → ℕ), (∀ R ∈ 𝒦, ∀ p ∈ relBig N₀ R (Groups.plaqs a),
        dU p.1 ≤ R.card + (2 * Nat.sqrt (Groups.plaqs a p.1) + 2) + D R) →
        |Real.log (∑ U ∈ stepClass g Q H M (rest a) (family a),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (Real.log (InterfaceWeight.scale β (ground g) (cylinder Q H H)) +
              (Real.log (constC (k := 2) Q H M β) +
                Real.log (constC (k := 2) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M β)) / 2 -
              β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ smallSets r N₀ ρ₀ a 𝒦, thMean Q₀ H L M β a R)| ≤
          1 + 2 * ((∑ q ∈ Pl, 2 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 2 *
              (Real.exp (r + 1 : ℕ) * Real.exp (-(dP q : ℝ) / 4))) +
            ∑ u ∈ U, 162 * Real.exp 2 * cellTerm (Groups.plaqs a u) (dU u)) +
          Real.exp (-(c / 4) * ρ₀) * (Real.exp (-(c / 4)) *
            (2 * (2 * r + 5) ^ 2 * Pl.card + 98 * ∑ u ∈ U, (Groups.plaqs a u : ℝ))) := by
  obtain ⟨β₁, main⟩ := exists_log_mass_small (c := c) (by linarith)
  obtain ⟨β₂, near⟩ := sum_theta_mean_cells hc
  obtain ⟨β₃, large⟩ := sum_large_thetas_le (c := c) (by linarith)
  refine ⟨max β₁ (max β₂ β₃), fun β hβ Q₀ Q g H L M Rm r N₀ s σ a good env room hH hQ hr V₀
    hV₀ e₀ ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h₃ : β₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨𝒦, h⟩ := main β h₁ Q₀ Q g H L M Rm r N₀ s σ a good env room hH hQ hr V₀ hV₀ e₀
  refine ⟨𝒦, fun ρ₀ boxes D far Pl hP U hU load B hB dP hdP dU hdU ↦ ?_⟩
  refine (h ρ₀).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · have mem : ∀ R ∈ smallSets r N₀ ρ₀ a 𝒦, R ∈ 𝒦 ∧ R.Nonempty ∧ FootLinked R := fun R hR ↦
      ⟨(mem_filter.1 hR).1, (mem_filter.1 hR).2.1⟩
    exact near β h₂ Q₀ Q H L M Rm r N₀ s σ a g _ good env room hr (fun R hR ↦ (mem R hR).2.2)
      (fun R hR ↦ ⟨(mem R hR).2.1, boxes R hR⟩) D (fun R hR ↦ far R (mem R hR).1) Pl
      (fun R hR ↦ hP R (mem R hR).1) U (fun R hR ↦ hU R (mem R hR).1) load dP
      (fun R hR ↦ hdP R (mem R hR).1) dU (fun R hR ↦ hdU R (mem R hR).1)
  · exact large β h₃ Q H L M Rm r N₀ s σ a g good env room hr 𝒦 ρ₀ Pl hP B hB U hU

end ColdIsing.Stepped
