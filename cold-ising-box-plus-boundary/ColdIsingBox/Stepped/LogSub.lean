/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogMass

/-!
# L14: the ratio of the weights of two classes of one box
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

/-- **L14.**  For two classes in the same box the constants of the box cancel. -/
theorem exists_log_mass_sub : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H L M Rm Rm' : ℕ) (b b' : Cell 2 → Col)
      (S S' : Finset (Cell 2 → Col)), Env g Q H L M Rm b S → Env g Q H L M Rm' b' S' →
      Room H (Rm + 1) → Room H (Rm' + 1) → 384 ≤ H → 24 * Q.card ≤ H →
      ∀ V ∈ stepClass g Q H M b S, stdGroups g V = ∅ →
      ∀ V' ∈ stepClass g Q H M b' S', stdGroups g V' = ∅ →
      ∃ 𝒦 : Finset (Finset (Site 2)), ∀ 𝒲 : Finset (Finset (Site 2)), 𝒦 ⊆ 𝒲 →
        |Real.log (∑ U ∈ stepClass g Q H M b S,
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            Real.log (∑ U ∈ stepClass g Q H M b' S',
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (∑ R ∈ 𝒲, (Thetas g Q H L M β b S R - Thetas g Q H L M β b' S' R) -
              β * ((cost (ground g) (cylinder Q H H) V : ℝ) -
                cost (ground g) (cylinder Q H H) V'))| ≤ 2 := by
  obtain ⟨β₀, main⟩ := exists_log_mass
  refine ⟨β₀, fun β hβ g Q H L M Rm Rm' b b' S S' env env' room room' hH hQ V hV e V' hV'
    e' ↦ ?_⟩
  obtain ⟨𝒦, h⟩ := main β hβ g Q H L M Rm b S env room hH hQ V hV e
  obtain ⟨𝒦', h'⟩ := main β hβ g Q H L M Rm' b' S' env' room' hH hQ V' hV' e'
  refine ⟨𝒦 ∪ 𝒦', fun 𝒲 sub ↦ ?_⟩
  have one := h 𝒲 (Thetas g Q H L M β b S)
  have two := h' 𝒲 (Thetas g Q H L M β b' S')
  have e1 : 𝒦 \ 𝒲 = ∅ := sdiff_eq_empty_iff_subset.2 (subset_union_left.trans sub)
  have e2 : 𝒦' \ 𝒲 = ∅ := sdiff_eq_empty_iff_subset.2 (subset_union_right.trans sub)
  simp only [e1, sub_self, abs_zero, sum_const_zero, sum_empty, add_zero] at one
  simp only [e2, sub_self, abs_zero, sum_const_zero, sum_empty, add_zero] at two
  rw [sum_sub_distrib]
  have a := abs_le.1 one
  have b := abs_le.1 two
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Comparing two sums with their main terms on the sets `S`. -/
theorem abs_sum_sub_sub_le {ι : Type*} [DecidableEq ι] (𝒲 S : Finset ι) (sub : S ⊆ 𝒲)
    (f g m m' : ι → ℝ) :
    |∑ R ∈ 𝒲, (f R - g R) - (∑ R ∈ S, m R - ∑ R ∈ S, m' R)| ≤
      ∑ R ∈ S, |f R - m R| + ∑ R ∈ S, |g R - m' R| + ∑ R ∈ 𝒲 \ S, |f R - g R| := by
  have split : ∑ R ∈ 𝒲, (f R - g R) - (∑ R ∈ S, m R - ∑ R ∈ S, m' R) =
      (∑ R ∈ S, (f R - m R) - ∑ R ∈ S, (g R - m' R)) + ∑ R ∈ 𝒲 \ S, (f R - g R) := by
    rw [← sum_sdiff sub]
    simp only [sum_sub_distrib]
    ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (abs_sum_le_sum_abs _ _))
  exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)

end ColdIsing.Stepped
