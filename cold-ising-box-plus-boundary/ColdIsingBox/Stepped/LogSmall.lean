/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogMass
public import ColdIsingBox.Stepped.FieldDeco
public import ColdIsingBox.Stepped.NearWeight

/-!
# The logarithm of the weight of a class as a sum over small relevant sets (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

/-- The connected relevant sets of at most `ρ₀` cells among `𝒦`. -/
noncomputable def smallSets (r N₀ ρ₀ : ℕ) (a : Cell 2 → Col) (𝒦 : Finset (Finset (Cell 2))) :
    Finset (Finset (Cell 2)) :=
  𝒦.filter fun R ↦ (R.Nonempty ∧ FootLinked R) ∧ R.card ≤ ρ₀ ∧ 0 < nR r N₀ a R

/-- **The logarithm of the weight of the class of a field** is a constant of the box, plus the
cost, plus the sum of `Θ♭` over the small relevant sets, up to the two error sums. -/
theorem exists_log_mass_small {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (g : Cell 2 → ℤ) (H L M Rm r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ)
      (a : Cell 2 → Col), Good s σ a → Env g Q H L M Rm (rest a) (family a) →
      Room H (Rm + 1) → 384 ≤ H → 24 * Q.card ≤ H → Nat.sqrt N₀ + 1 ≤ r →
      ∀ V₀ ∈ stepClass g Q H M (rest a) (family a), stdGroups g V₀ = ∅ →
      ∃ 𝒦 : Finset (Finset (Site 2)), ∀ ρ₀ : ℕ,
        |Real.log (∑ U ∈ stepClass g Q H M (rest a) (family a),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (Real.log (InterfaceWeight.scale β (ground g) (cylinder Q H H)) +
              (Real.log (constC (k := 2) Q H M β) +
                Real.log (constC (k := 2) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M β)) / 2 -
              β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ smallSets r N₀ ρ₀ a 𝒦, thMean Q₀ H L M β a R)| ≤
          1 + ∑ R ∈ smallSets r N₀ ρ₀ a 𝒦,
              |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| +
            ∑ R ∈ 𝒦.filter (fun R ↦ ρ₀ < R.card),
              |Thetas g Q H L M β (rest a) (family a) R| := by
  obtain ⟨β₁, total⟩ := exists_log_mass
  obtain ⟨β₂, support⟩ := thetas_support
  obtain ⟨β₃, bound⟩ := abs_thetas_le hc
  refine ⟨max β₁ (max β₂ β₃), fun β hβ Q₀ Q g H L M Rm r N₀ s σ a good env room hH hQ hr V₀
    hV₀ e₀ ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h₃ : β₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨𝒦, h⟩ := total β h₁ g Q H L M Rm _ _ env room hH hQ V₀ hV₀ e₀
  refine ⟨𝒦, fun ρ₀ ↦ ?_⟩
  refine (h (smallSets r N₀ ρ₀ a 𝒦) (thMean Q₀ H L M β a)).trans (add_le_add le_rfl ?_)
  have eq : ∑ R ∈ (𝒦 \ smallSets r N₀ ρ₀ a 𝒦).filter (fun R ↦ ρ₀ < R.card),
      |Thetas g Q H L M β (rest a) (family a) R| =
      ∑ R ∈ 𝒦 \ smallSets r N₀ ρ₀ a 𝒦, |Thetas g Q H L M β (rest a) (family a) R| := by
    refine sum_filter_of_ne fun R hR ne ↦ ?_
    by_contra small
    obtain ⟨mem, out⟩ := mem_sdiff.1 hR
    have nz : Thetas g Q H L M β (rest a) (family a) R ≠ 0 := fun z ↦ ne (by rw [z, abs_zero])
    refine out (mem_filter.2 ⟨mem, support β h₂ g Q H L M Rm _ _ env room R nz, by omega, ?_⟩)
    refine Nat.pos_of_ne_zero fun zero ↦ nz ?_
    have one := bound β h₃ g Q H L M Rm _ _ env room r N₀ hr R
    rw [relevance_eq_nR ⟨good.near.column, good.near.finite⟩ good.few, zero, Nat.cast_zero,
      mul_zero] at one
    exact abs_nonpos_iff.1 one
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
    fun _ _ _ ↦ abs_nonneg _

end ColdIsing.Stepped
