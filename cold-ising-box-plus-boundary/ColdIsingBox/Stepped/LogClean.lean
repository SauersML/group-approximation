/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogCells
public import ColdIsingBox.Stepped.Bdist

/-!
# L10 with the plaquettes, cells and distances chosen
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

/-- The relevant plaquettes of the sets of `𝒦`. -/
noncomputable def relAll (r : ℕ) (𝒦 : Finset (Finset (Cell 2))) {a : Cell 2 → Col}
    (ha : ∀ x, IsColumn (a x)) : Finset (Plaq 2) :=
  𝒦.biUnion fun R ↦ (finite_relPlaq ha r R).toFinset

/-- The large cells of the sets of `𝒦`. -/
noncomputable def bigAll (N₀ : ℕ) (𝒦 : Finset (Finset (Cell 2))) (a : Cell 2 → Col) {B : ℕ}
    (hB : ∀ u, Groups.plaqs a u ≤ B) : Finset (Cell 2) :=
  𝒦.biUnion fun R ↦ (finite_relBig hB N₀ R).toFinset.image Prod.fst

theorem mem_relAll {r : ℕ} {𝒦 : Finset (Finset (Cell 2))} {a : Cell 2 → Col}
    {ha : ∀ x, IsColumn (a x)} {R : Finset (Cell 2)} (hR : R ∈ 𝒦) {q : Plaq 2}
    (hq : q ∈ relPlaq r R a) : q ∈ relAll r 𝒦 ha :=
  mem_biUnion.2 ⟨R, hR, (Set.Finite.mem_toFinset _).2 hq⟩

theorem mem_bigAll {N₀ B : ℕ} {𝒦 : Finset (Finset (Cell 2))} {a : Cell 2 → Col}
    {hB : ∀ u, Groups.plaqs a u ≤ B} {R : Finset (Cell 2)} (hR : R ∈ 𝒦) {p : Cell 2 × Cell 2}
    (hp : p ∈ relBig N₀ R (Groups.plaqs a)) : p.1 ∈ bigAll N₀ 𝒦 a hB :=
  mem_biUnion.2 ⟨R, hR, mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hp)⟩

theorem load_bigAll {N₀ B : ℕ} {𝒦 : Finset (Finset (Cell 2))} {a : Cell 2 → Col}
    {hB : ∀ u, Groups.plaqs a u ≤ B} {u : Cell 2} (h : u ∈ bigAll N₀ 𝒦 a hB) :
    N₀ < Groups.plaqs a u := by
  obtain ⟨R, -, h⟩ := mem_biUnion.1 h
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h
  exact ((Set.Finite.mem_toFinset _).1 hp).2.1

/-- **L10 with all choices made.**  Only the boxes of the small sets are left to supply. -/
theorem exists_log_mass_clean {c : ℝ} (hc : 160 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (g : Cell 2 → ℤ) (H L M Rm r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ)
      (a : Cell 2 → Col) (good : Good s σ a), Env g Q H L M Rm (rest a) (family a) →
      Room H (Rm + 1) → 384 ≤ H → 24 * Q.card ≤ H → Nat.sqrt N₀ + 1 ≤ r →
      ∀ V₀ ∈ stepClass g Q H M (rest a) (family a), stdGroups g V₀ = ∅ →
      ∀ B : ℕ, ∀ hB : ∀ u, Groups.plaqs a u ≤ B,
      ∃ 𝒦 : Finset (Finset (Site 2)), ∀ ρ₀ : ℕ,
      (∀ R ∈ smallSets r N₀ ρ₀ a 𝒦, Envs Q₀ H L M a R ∧
        (∃ Q₁ Rm', Env g Q₁ H L M Rm' (rest a) (family a) ∧ Room H (Rm' + 1) ∧
          Q ⊆ Q₁ ∧ Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀) ∧
        ∃ Q₂ Rm'', Env g Q₂ H L M Rm'' (rest a) (family a) ∧ Room H (Rm'' + 2) ∧ Q ⊆ Q₂ ∧
          Q₂.image mirrorCell = Q₀.image fun x ↦ x + pin Q₀ (R.image mirrorCell)) →
        |Real.log (∑ U ∈ stepClass g Q H M (rest a) (family a),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (Real.log (InterfaceWeight.scale β (ground g) (cylinder Q H H)) +
              (Real.log (constC (k := 2) Q H M β) +
                Real.log (constC (k := 2) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M β)) / 2 -
              β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ smallSets r N₀ ρ₀ a 𝒦, thMean Q₀ H L M β a R)| ≤
          1 + 2 * ((∑ q ∈ relAll r 𝒦 good.near.column, 2 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 2 *
              (Real.exp (r + 1 : ℕ) * Real.exp (-(pdist Q q : ℝ) / 4))) +
            ∑ u ∈ bigAll N₀ 𝒦 a hB,
              162 * Real.exp 2 * cellTerm (Groups.plaqs a u) (bdist Q u)) +
          Real.exp (-(c / 4) * ρ₀) * (Real.exp (-(c / 4)) *
            (2 * (2 * r + 5) ^ 2 * (relAll r 𝒦 good.near.column).card +
              98 * ∑ u ∈ bigAll N₀ 𝒦 a hB, (Groups.plaqs a u : ℝ))) := by
  obtain ⟨β₀, main⟩ := exists_log_mass_cells hc
  refine ⟨β₀, fun β hβ Q₀ Q g H L M Rm r N₀ s σ a good env room hH hQ hr V₀ hV₀ e₀ B hB ↦ ?_⟩
  obtain ⟨𝒦, h⟩ := main β hβ Q₀ Q g H L M Rm r N₀ s σ a good env room hH hQ hr V₀ hV₀ e₀
  refine ⟨𝒦, fun ρ₀ boxes ↦ ?_⟩
  have linked : ∀ R ∈ smallSets r N₀ ρ₀ a 𝒦, FootLinked R := fun R hR ↦
    (mem_filter.1 hR).2.1.2
  exact h ρ₀ boxes (sdist Q) (fun R _ y hy z hz ↦ sdist_far hy hz) (relAll r 𝒦 good.near.column)
    (fun R hR q hq ↦ mem_relAll hR hq) (bigAll N₀ 𝒦 a hB) (fun R hR p hp ↦ mem_bigAll hR hp)
    (fun u hu ↦ le_trans (Nat.le_add_left 1 _) (load_bigAll hu)) B hB (pdist Q)
    (fun R hR q hq ↦ pdist_le (linked R hR) hq) (bdist Q)
    (fun R hR p hp ↦ bdist_big (linked R hR) hp)

end ColdIsing.Stepped
