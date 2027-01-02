/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogMass
public import ColdIsingBox.Stepped.LargeSets
public import ColdIsingBox.Stepped.NearWeight

/-!
# The large sets in the sum of `Θsym` (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

/-- **The sum of `Θsym` over the large sets** of any family is small. -/
theorem sum_large_thetas_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q : Finset (Site 2)) (H L M Rm r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col)
      (g : Cell 2 → ℤ), Good s σ a → Env g Q H L M Rm (rest a) (family a) → Room H (Rm + 1) →
      Nat.sqrt N₀ + 1 ≤ r → ∀ (𝒦 : Finset (Finset (Cell 2))) (ρ₀ : ℕ) (Pl : Finset (Plaq 2)),
      (∀ R ∈ 𝒦, ∀ q ∈ relPlaq r R a, q ∈ Pl) → ∀ B : ℕ, (∀ u, Groups.plaqs a u ≤ B) →
      ∀ U : Finset (Cell 2), (∀ R ∈ 𝒦, ∀ p ∈ relBig N₀ R (Groups.plaqs a), p.1 ∈ U) →
      ∑ R ∈ 𝒦.filter (fun R ↦ ρ₀ < R.card), |Thetas g Q H L M β (rest a) (family a) R| ≤
        Real.exp (-(c / 4) * ρ₀) * (Real.exp (-(c / 4)) *
          (2 * (2 * r + 5) ^ 2 * Pl.card + 98 * ∑ u ∈ U, (Groups.plaqs a u : ℝ))) := by
  obtain ⟨β₁, support⟩ := thetas_support
  obtain ⟨β₂, bound⟩ := abs_thetas_le hc
  refine ⟨max β₁ β₂, fun β hβ Q H L M Rm r N₀ s σ a g good env room hr 𝒦 ρ₀ Pl hP B hB U hU ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨S, hS⟩ : ∃ S : Finset (Finset (Cell 2)),
      S = (𝒦.filter fun R ↦ ρ₀ < R.card).filter FootLinked := ⟨_, rfl⟩
  have eq : ∑ R ∈ S, |Thetas g Q H L M β (rest a) (family a) R| =
      ∑ R ∈ 𝒦.filter (fun R ↦ ρ₀ < R.card), |Thetas g Q H L M β (rest a) (family a) R| := by
    rw [hS]
    refine sum_filter_of_ne fun R _ ne ↦ ?_
    exact (support β h₁ g Q H L M Rm _ _ env room R fun z ↦ ne (by rw [z, abs_zero])).2
  rw [← eq]
  have mem : ∀ R ∈ S, R ∈ 𝒦 ∧ ρ₀ < R.card ∧ FootLinked R := by
    intro R hR
    rw [hS, mem_filter, mem_filter] at hR
    exact ⟨hR.1.1, hR.1.2, hR.2⟩
  refine sum_large_sets_le (rm := r) (N₀ := N₀) (c := c) (by linarith) good.near.column
    (fun R hR ↦ (mem R hR).2.2) (fun R hR ↦ (mem R hR).2.1) _ (fun R _ ↦ ?_) Pl
    (fun R hR ↦ hP R (mem R hR).1) hB U fun R hR ↦ hU R (mem R hR).1
  rw [abs_abs]
  have one := bound β h₂ g Q H L M Rm _ _ env room r N₀ hr R
  rwa [relevance_eq_nR ⟨good.near.column, good.near.finite⟩ good.few] at one

end ColdIsing.Stepped
