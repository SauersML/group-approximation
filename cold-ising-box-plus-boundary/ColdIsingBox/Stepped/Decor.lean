/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Independent decorations

The probability part of lemma L13 of `DESIGN-P7.md`.  A set of decorations `D ⊆ 𝓡` has the weight
`∏_{R ∈ D} q_R`; the weights of the sets that avoid `T` are a proportion at least
`exp (-∑_{T} q)`, and those of the sets that contain `C` a proportion at most `∏_{C} q`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Stepped

open Finset

variable {α : Type*} [DecidableEq α] {q : α → ℝ} {𝓡 T C : Finset α}

theorem sum_powerset_prod (q : α → ℝ) (𝓡 : Finset α) :
    ∑ D ∈ 𝓡.powerset, ∏ R ∈ D, q R = ∏ R ∈ 𝓡, (1 + q R) :=
  (prod_one_add 𝓡).symm

/-- **Avoiding `T`.** -/
theorem exp_mul_sum_le_sum_avoid (hq : ∀ R ∈ 𝓡, 0 ≤ q R) (hT : T ⊆ 𝓡) :
    Real.exp (-∑ R ∈ T, q R) * ∑ D ∈ 𝓡.powerset, ∏ R ∈ D, q R ≤
      ∑ D ∈ (𝓡 \ T).powerset, ∏ R ∈ D, q R := by
  rw [sum_powerset_prod, sum_powerset_prod, ← prod_sdiff hT]
  have h₁ : ∏ R ∈ T, (1 + q R) ≤ Real.exp (∑ R ∈ T, q R) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun R hR ↦ ?_) fun R _ ↦ ?_
    · have := hq R (hT hR)
      linarith
    · have := Real.add_one_le_exp (q R)
      linarith
  have h₂ : Real.exp (-∑ R ∈ T, q R) * ∏ R ∈ T, (1 + q R) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₃ : 0 ≤ ∏ R ∈ 𝓡 \ T, (1 + q R) := prod_nonneg fun R hR ↦ by
    have := hq R (mem_sdiff.1 hR).1
    linarith
  have := mul_le_mul_of_nonneg_left h₂ h₃
  rw [mul_one] at this
  refine le_trans (le_of_eq ?_) this
  ring

/-- **Containing `C`.** -/
theorem sum_contain_le (hq : ∀ R ∈ 𝓡, 0 ≤ q R) (hC : C ⊆ 𝓡) :
    ∑ D ∈ 𝓡.powerset.filter (C ⊆ ·), ∏ R ∈ D, q R ≤
      (∏ R ∈ C, q R) * ∑ D ∈ 𝓡.powerset, ∏ R ∈ D, q R := by
  have img : 𝓡.powerset.filter (C ⊆ ·) = (𝓡 \ C).powerset.image (C ∪ ·) := by
    ext D
    rw [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨h, hCD⟩
      exact ⟨D \ C, mem_powerset.2 (sdiff_subset_sdiff h Subset.rfl), union_sdiff_of_subset hCD⟩
    · rintro ⟨E, hE, rfl⟩
      exact ⟨union_subset hC ((mem_powerset.1 hE).trans sdiff_subset), subset_union_left⟩
  have dis : ∀ E ∈ (𝓡 \ C).powerset, Disjoint C E := fun E hE ↦
    disjoint_sdiff.mono_right (mem_powerset.1 hE)
  have inj : Set.InjOn (C ∪ ·) ↑(𝓡 \ C).powerset := by
    intro E hE F hF h
    have e : (C ∪ E) \ C = (C ∪ F) \ C := congrArg (· \ C) h
    rwa [union_sdiff_cancel_left (dis E hE), union_sdiff_cancel_left (dis F hF)] at e
  rw [img, sum_image inj, sum_congr rfl fun E hE ↦ prod_union (f := q) (dis E hE), ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun R hR ↦ hq R (hC hR))
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.2 sdiff_subset) fun D hD _ ↦
    prod_nonneg fun R hR ↦ hq R (mem_powerset.1 hD hR)

/-- **Union bound**: the sets that contain one of the members of `𝒞`. -/
theorem sum_exists_le (hq : ∀ R ∈ 𝓡, 0 ≤ q R) (𝒞 : Finset (Finset α)) (h𝒞 : ∀ C ∈ 𝒞, C ⊆ 𝓡) :
    ∑ D ∈ 𝓡.powerset.filter (fun D ↦ ∃ C ∈ 𝒞, C ⊆ D), ∏ R ∈ D, q R ≤
      (∑ C ∈ 𝒞, ∏ R ∈ C, q R) * ∑ D ∈ 𝓡.powerset, ∏ R ∈ D, q R := by
  have nn : ∀ D ∈ 𝓡.powerset, 0 ≤ ∏ R ∈ D, q R := fun D hD ↦
    prod_nonneg fun R hR ↦ hq R (mem_powerset.1 hD hR)
  have split : ∑ D ∈ 𝓡.powerset.filter (fun D ↦ ∃ C ∈ 𝒞, C ⊆ D), ∏ R ∈ D, q R ≤
      ∑ C ∈ 𝒞, ∑ D ∈ 𝓡.powerset.filter (C ⊆ ·), ∏ R ∈ D, q R := by
    rw [sum_filter, sum_congr rfl fun C _ ↦ sum_filter (C ⊆ ·) fun D : Finset α ↦ ∏ R ∈ D, q R,
      sum_comm]
    refine sum_le_sum fun D hD ↦ ?_
    have each : ∀ C ∈ 𝒞, 0 ≤ if C ⊆ D then ∏ R ∈ D, q R else 0 := fun C _ ↦ by
      split_ifs
      · exact nn D hD
      · exact le_rfl
    split_ifs with h
    · obtain ⟨C, hC, hCD⟩ := h
      have := single_le_sum each hC
      rwa [if_pos hCD] at this
    · exact sum_nonneg each
  refine split.trans ?_
  rw [sum_mul]
  exact sum_le_sum fun C hC ↦ sum_contain_le hq (h𝒞 C hC)

end ColdIsing.Stepped
