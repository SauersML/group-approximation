/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.StepPaths
public import ColdIsingBox.Stepped.Tall

/-!
# The changes under removal of standard groups are bounded by the flip energy

For a set `Ts` of typical stepped interfaces, over all bases and special groups at once, the sum
over the interfaces and their standard groups of the squared change of the conditional mean when
the group is removed is at most a power of `L` times the flip energy, plus a small error.  This
bounds the main term of `exists_cond_vari_le`.  The hypothesis `SpecDetermined g` is still open.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd bdry spins ind cost touching NoBubble Isolated Escapes)
open ColdIsing.Columns (ground site)
open ColdIsing.Frame (cylinder Sizes IsRegion)
open ColdIsing.TypicalInterfaces (typicalInterfaces)
open Bubbles (Labelled massOf meanOf flipEnergy coldFrom)

variable {m : ℕ}

/-- **The sum over the interfaces and their standard groups is bounded by the flip energy.** -/
theorem exists_pair_sum_le (hk : 2 ≤ m + 1) : ∃ c₁ c : ℝ, 0 ≤ c₁ ∧ 1 ≤ c ∧
    ∀ (C β p : ℝ) (L H₀ r : ℕ) (Q : Finset (Site (m + 1))) (D : Finset (Site (m + 1 + 1)))
      (𝒥 : Finset (Finset (Cell (m + 1)))), c ≤ C → c + C ≤ β → 3 ≤ (L : ℝ) → C ≤ L →
      Sizes (m + 1) L H₀ L Q → IsRegion Q H₀ (C * Real.log L / 2) D →
      D.card ≤ L ^ (m + 1 + 2) → c₁ * Real.log L ≤ r → (r : ℝ) ≤ (c₁ + 1) * Real.log L →
      (∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
        (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) → ∃ I ∈ 𝒥, J ⊆ I ∧ I.card ≤ r + 1) →
      ∀ (g : Cell (m + 1) → ℤ) (Hs ρ h : ℕ)
        (Ts : Finset (Finset (Site (m + 1 + 1)))),
        StepSet g Q Hs ρ (typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀)) Ts →
        (∀ w ∈ D, |w 0| ≤ (h : ℤ)) → 1 ≤ p →
        ((cylinder Q Hs Hs).card : ℝ) ≤ Real.exp (p * Real.log L) →
        4 * h + 2 * ρ + 2 * ⌊Real.log L⌋₊ + ⌈p * Real.log L⌉₊ + 30 ≤ Hs →
        SpecDetermined g → p ≤ β → (Hs : ℝ) ≤ Real.exp (p * Real.log L) →
        coldFrom (m + 1 + 1) ≤ β →
        ∀ (F : Finset (Site (m + 1 + 1)) → ℝ) (lo hi : ℝ),
          (∀ W ⊆ cylinder Q Hs Hs, lo ≤ F W ∧ F W ≤ hi) → ∀ n : ℕ, 2 * (m + 1 + 1) ≤ n →
          ∑ U ∈ Ts, ∑ G ∈ stdGroups g U,
              massOf β (ground g) (cylinder Q Hs Hs) U *
                (meanOf β (ground g) (cylinder Q Hs Hs) F U -
                  meanOf β (ground g) (cylinder Q Hs Hs) F (removeW g U G)) ^ 2 ≤
            6 * ((L : ℝ) ^ (c * β)) ^ 5 *
              (6 * ((cylinder Q Hs Hs).card : ℝ) ^ 3 * Real.exp (3 * β * n) *
                  flipEnergy β (ground g) (cylinder Q Hs Hs) F +
                2 * ((cylinder Q Hs Hs).card : ℝ) ^ 2 *
                  Real.exp (-(β - coldFrom (m + 1 + 1)) * n) * (hi - lo) ^ 2) := by
  obtain ⟨c₁, c, hc₁, hc, h⟩ := exists_step_paths (m := m) hk
  refine ⟨c₁, c, hc₁, hc, ?_⟩
  intro C β p L H₀ r Q D 𝒥 hC hβ hL hCL hS hD hDcard hr₁ hr₂ hrows g Hs ρ h' Ts hTs hDh hp
    hDs hroom hdet hpβ hHs hcold F lo hi hF n hn
  obtain ⟨K, Lab, len, V, v, label, hK, hlab, h₀, h₁⟩ :=
    h C β p L H₀ r Q D 𝒥 hC hβ hL hCL hS hD hDcard hr₁ hr₂ hrows g Hs ρ h' Ts hTs hDh hp hDs
      hroom hdet hpβ hHs
  have hsum := hlab.sum_le (by omega) hcold (escapes_step hTs.data) hF hn
  rw [Finset.sum_sigma] at hsum
  have e : ∑ U ∈ Ts, ∑ G ∈ stdGroups g U,
        massOf β (ground g) (cylinder Q Hs Hs) U *
          (meanOf β (ground g) (cylinder Q Hs Hs) F U -
            meanOf β (ground g) (cylinder Q Hs Hs) F (removeW g U G)) ^ 2 =
      ∑ U ∈ Ts, ∑ G ∈ stdGroups g U,
        massOf β (ground g) (cylinder Q Hs Hs) (V ⟨U, G⟩ 0) *
          (meanOf β (ground g) (cylinder Q Hs Hs) F (V ⟨U, G⟩ 0) -
            meanOf β (ground g) (cylinder Q Hs Hs) F (V ⟨U, G⟩ (len ⟨U, G⟩))) ^ 2 := by
    refine Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr rfl fun G hG ↦ ?_
    have hi' : (⟨U, G⟩ : ColdIsing.Frame.Pairs (m + 1)) ∈ Ts.sigma fun U ↦ stdGroups g U :=
      Finset.mem_sigma.2 ⟨hU, hG⟩
    rw [h₀ _ hi', h₁ _ hi']
  rw [e]
  refine hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 5) (by norm_num)) ?_)
  refine add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (Bubbles.flipEnergy_nonneg F)) (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (sq_nonneg _))

end ColdIsing.Stepped
