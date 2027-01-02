/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.WordMass
public import ColdIsingBox.Stepped.ClassMass
public import ColdIsingBox.Stepped.Sym
public import ColdIsingBox.Stepped.Support
public import ColdIsingBox.Stepped.BlockWeight

/-!
# The logarithm of the weight of a class against any sum over cell sets (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

/-- **The logarithm of the weight of a class** is a constant of the box, plus the cost of its
interface, plus the sum of any `f` over any family, up to the two error sums. -/
theorem exists_log_mass : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H L M Rm : ℕ) (b₀ : Cell 2 → Col)
      (S : Finset (Cell 2 → Col)), Env g Q H L M Rm b₀ S → Room H (Rm + 1) → 384 ≤ H →
      24 * Q.card ≤ H → ∀ V₀ ∈ stepClass g Q H M b₀ S, stdGroups g V₀ = ∅ →
      ∃ 𝒦 : Finset (Finset (Site 2)),
      ∀ (𝓡 : Finset (Finset (Site 2))) (f : Finset (Site 2) → ℝ),
        |Real.log (∑ U ∈ stepClass g Q H M b₀ S,
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (Real.log (InterfaceWeight.scale β (ground g) (cylinder Q H H)) +
              (Real.log (constC (k := 2) Q H M β) +
                Real.log (constC (k := 2) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M β)) / 2 -
              β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) + ∑ R ∈ 𝓡, f R)| ≤
          1 + ∑ R ∈ 𝓡, |Thetas g Q H L M β b₀ S R - f R| +
            ∑ R ∈ 𝒦 \ 𝓡, |Thetas g Q H L M β b₀ S R| := by
  obtain ⟨β₁, upper⟩ := exists_class_mass_le (k := 2) le_rfl
  obtain ⟨β₂, lower⟩ := exists_class_mass_ge (k := 2) le_rfl
  obtain ⟨β₃, total⟩ := exists_sum_thetas (k := 2) le_rfl
  obtain ⟨β₄, theta⟩ := exists_theta (k := 2) (c := 0) le_rfl le_rfl
  refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β hβ g Q H L M Rm b₀ S env room hH hQ V₀ hV₀ e₀ ↦ ?_⟩
  have h₁ : β₁ ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have h₂ : β₂ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have h₃ : β₃ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have h₄ : β₄ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (L : ℤ) + 2 := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Finset (Finset (Site 2)), 𝒦 = rangeC g Q H M b₀ S ∪
      (rangeC (flipG c g) (Q.image (flipB c).σ.ρ) H M ((flipB c).τ.map b₀)
        (S.image (flipB c).σ.map)).image (image (flipB c).σ.ρ) := ⟨_, rfl⟩
  refine ⟨𝒦, fun 𝓡 f ↦ ?_⟩
  obtain ⟨𝓡', h𝓡⟩ : ∃ 𝓡' : Finset (Finset (Site 2)), 𝓡' = 𝓡 ∪ 𝒦 := ⟨_, rfl⟩
  have sub : 𝓡 ⊆ 𝓡' := by
    rw [h𝓡]
    exact subset_union_left
  have rest' : 𝓡' \ 𝓡 = 𝒦 \ 𝓡 := by
    rw [h𝓡, union_sdiff_left]
  rw [← rest']
  have r₁ : rangeC g Q H M b₀ S ⊆ 𝓡' := by
    rw [h𝓡, h𝒦]
    exact subset_union_left.trans subset_union_right
  have r₂ : rangeC (flipG c g) (Q.image (flipB c).σ.ρ) H M ((flipB c).τ.map b₀)
      (S.image (flipB c).σ.map) ⊆ 𝓡'.image (image (flipB c).σ.ρ) := by
    intro T hT
    refine mem_image.2 ⟨T.image (flipB c).σ.ρ, ?_, flip_image_image c T⟩
    rw [h𝓡, h𝒦]
    exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hT))
  have sum := total β h₃ g Q H L M Rm b₀ S env room (by omega) 𝓡'
  rw [← hc] at sum
  replace sum := sum r₁ r₂
  have env' := flip_env le_rfl env room
  rw [← hc] at env'
  have C0 := (theta β h₄ g Q H L M Rm b₀ S env).1
  have C1 := (theta β h₄ _ _ H L M (Rm + 1) _ _ env').1
  have up := upper β h₁ g Q H L M Rm b₀ S env hH (by omega) V₀ hV₀ e₀
  have low := lower β h₂ g Q H L M Rm b₀ S env hH (by omega) V₀ hV₀ e₀
  have A0 : 0 < InterfaceWeight.scale β (ground g) (cylinder Q H H) :=
    InterfaceWeight.scale_pos
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = -β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
      cost (ground g) (cylinder Q H H) ∅) + ∑ R ∈ rangeC g Q H M b₀ S,
        Theta g Q H M β b₀ S R := ⟨_, rfl⟩
  rw [← hE] at up low
  have logs : ∀ t : ℝ, Real.log (InterfaceWeight.scale β (ground g) (cylinder Q H H) *
      Real.exp t * constC (k := 2) Q H M β * Real.exp E) =
      Real.log (InterfaceWeight.scale β (ground g) (cylinder Q H H)) + t +
        Real.log (constC (k := 2) Q H M β) + E := by
    intro t
    rw [Real.log_mul (mul_pos (mul_pos A0 (Real.exp_pos _)) C0).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos A0 (Real.exp_pos _)).ne' C0.ne',
      Real.log_mul A0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have pos := lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos A0 (Real.exp_pos (-1))) C0) (Real.exp_pos E)) low
  have a := Real.log_le_log pos up
  have b := Real.log_le_log (mul_pos (mul_pos (mul_pos A0 (Real.exp_pos (-1))) C0)
    (Real.exp_pos E)) low
  rw [logs] at a b
  have split := sum_sdiff (f := fun R ↦ Thetas g Q H L M β b₀ S R) sub
  have e₁ : |∑ R ∈ 𝓡, (Thetas g Q H L M β b₀ S R - f R)| ≤
      ∑ R ∈ 𝓡, |Thetas g Q H L M β b₀ S R - f R| := abs_sum_le_sum_abs _ _
  have e₂ : |∑ R ∈ 𝓡' \ 𝓡, Thetas g Q H L M β b₀ S R| ≤
      ∑ R ∈ 𝓡' \ 𝓡, |Thetas g Q H L M β b₀ S R| := abs_sum_le_sum_abs _ _
  rw [sum_sub_distrib] at e₁
  rw [abs_le] at e₁ e₂ ⊢
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]

/-- **`Θsym` vanishes** on sets which are empty or not connected. -/
theorem thetas_support : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H L M Rm : ℕ) (b₀ : Cell 2 → Col)
      (S : Finset (Cell 2 → Col)), Env g Q H L M Rm b₀ S → Room H (Rm + 1) →
      ∀ R : Finset (Site 2), Thetas g Q H L M β b₀ S R ≠ 0 → R.Nonempty ∧ FootLinked R := by
  obtain ⟨β₀, h⟩ := theta_support (k := 2) le_rfl
  refine ⟨β₀, fun β hβ g Q H L M Rm b₀ S env room R h0 ↦ ?_⟩
  by_cases one : Theta g Q H M β b₀ S R = 0
  · have two : ThetaF g Q H L M β b₀ S R ≠ 0 := fun two ↦ h0 (by
      unfold Thetas
      rw [one, two, add_zero, zero_div])
    obtain ⟨ne, li⟩ := h β hβ _ _ H L M (Rm + 1) _ _ (flip_env le_rfl env room) _ two
    have back := footLinked_map (flipB (k := 2) ((L : ℤ) + 2)).σ li
    rw [flip_image_image] at back
    exact ⟨image_nonempty.1 ne, back⟩
  · exact h β hβ g Q H L M Rm b₀ S env R one

end ColdIsing.Stepped
