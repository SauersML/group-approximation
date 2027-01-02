/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Ramp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From products of test functions to products of smooth functions with compact support

A product of differences is a sum of products with signs, and the signs add up to `0`.  So the
reference function that is subtracted from every product disappears.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Topology

namespace FiniteRangeExclusion.Growth.Law

variable {Θ J S : Type} [Fintype J]

/-- A product of multiples of differences, as a sum of products minus an arbitrary number. -/
lemma several_eq_sum [DecidableEq J] [Nonempty J] {f F₁ F₀ : J → (S → ℝ) → ℝ} {c : J → ℝ}
    (h : ∀ j z, f j z = c j * (F₁ j z - F₀ j z)) (a : ℝ) (z : J × S → ℝ) :
    several f z = ∑ σ : J → Bool, (∏ j, c j * bif σ j then 1 else -1) *
      (several (fun j ↦ bif σ j then F₁ j else F₀ j) z - a) := by
  have h1 : ∑ σ : J → Bool, ∏ j, c j * (bif σ j then (1 : ℝ) else -1) = 0 := by
    have h0 := Fintype.prod_sum fun (j : J) (b : Bool) ↦ c j * (bif b then (1 : ℝ) else -1)
    rw [← h0]
    obtain ⟨j⟩ := ‹Nonempty J›
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fintype.sum_bool, cond_true, cond_false]
    ring
  have h2 : several f z = ∑ σ : J → Bool, (∏ j, c j * bif σ j then 1 else -1) *
      several (fun j ↦ bif σ j then F₁ j else F₀ j) z := by
    have h0 := Fintype.prod_sum fun (j : J) (b : Bool) ↦
      c j * (bif b then (1 : ℝ) else -1) * (bif b then F₁ j else F₀ j) fun s ↦ z (j, s)
    calc several f z = ∏ j, ∑ b : Bool,
          c j * (bif b then (1 : ℝ) else -1) * (bif b then F₁ j else F₀ j) fun s ↦ z (j, s) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [h, Fintype.sum_bool]
          simp only [cond_true, cond_false]
          ring
      _ = _ := h0
      _ = _ := Finset.sum_congr rfl fun σ _ ↦ Finset.prod_mul_distrib
  have h3 : ∑ σ : J → Bool, (∏ j, c j * bif σ j then (1 : ℝ) else -1) * a = 0 := by
    rw [← Finset.sum_mul, h1, zero_mul]
  rw [h2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h3, sub_zero]

/-- The step for an arbitrary class of functions. -/
theorem agree_bumps_of_class [Nonempty J] [Fintype S] {l : Filter Θ} {𝒞 : Set ((S → ℝ) → ℝ)}
    {a : Θ → (J × S → ℝ) → ℝ} {M M' : Θ → Measure (J × S → ℝ)}
    (h𝒞 : ∀ f ∈ bumps S, ∃ (c : ℝ) (F₁ F₀ : (S → ℝ) → ℝ), F₁ ∈ 𝒞 ∧ F₀ ∈ 𝒞 ∧
      ∀ z, f z = c * (F₁ z - F₀ z))
    (h : Agree l 𝒞 a M M') : Agree l (bumps S) (fun _ _ ↦ 0) M M' := by
  classical
  intro f hf
  choose c F₁ F₀ h₁ h₀ e using fun j ↦ h𝒞 (f j) (hf j)
  set G : (J → Bool) → J → (S → ℝ) → ℝ := fun σ j ↦ bif σ j then F₁ j else F₀ j with hGdef
  set A : (J → Bool) → ℝ := fun σ ↦ ∏ j, c j * bif σ j then 1 else -1 with hAdef
  have hG : ∀ σ j, G σ j ∈ 𝒞 := by
    intro σ j
    change (bif σ j then F₁ j else F₀ j) ∈ 𝒞
    cases σ j
    · exact h₀ j
    · exact h₁ j
  have ex : ∀ T z, several f z = ∑ σ, A σ * (several (G σ) z - a T z) :=
    fun T z ↦ several_eq_sum e (a T z) z
  have hint : ∀ᶠ T in l, ∀ σ, Integrable (fun z ↦ several (G σ) z - a T z) (M T) ∧
      Integrable (fun z ↦ several (G σ) z - a T z) (M' T) :=
    eventually_all.2 fun σ ↦ (h (G σ) (hG σ)).1
  change (∀ᶠ T in l, Integrable (fun z ↦ several f z - 0) (M T) ∧
      Integrable (fun z ↦ several f z - 0) (M' T)) ∧
    Tendsto (fun T ↦ ∫ z, (several f z - 0) ∂M T - ∫ z, (several f z - 0) ∂M' T) l (𝓝 0)
  simp only [sub_zero]
  constructor
  · filter_upwards [hint] with T hT
    have key : ∀ N : Measure (J × S → ℝ), (∀ σ, Integrable (fun z ↦ several (G σ) z - a T z) N) →
        Integrable (several f) N := fun N hN ↦
      (integrable_finsetSum Finset.univ fun σ _ ↦ (hN σ).const_mul (A σ)).congr
        (ae_of_all _ fun z ↦ (ex T z).symm)
    exact ⟨key _ fun σ ↦ (hT σ).1, key _ fun σ ↦ (hT σ).2⟩
  · have lim : Tendsto (fun T ↦ ∑ σ, A σ * (∫ z, (several (G σ) z - a T z) ∂M T -
        ∫ z, (several (G σ) z - a T z) ∂M' T)) l (𝓝 (∑ σ : J → Bool, A σ * 0)) :=
      tendsto_finsetSum Finset.univ fun σ _ ↦ (h (G σ) (hG σ)).2.const_mul (A σ)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    refine lim.congr' ?_
    filter_upwards [hint] with T hT
    have key : ∀ N : Measure (J × S → ℝ), (∀ σ, Integrable (fun z ↦ several (G σ) z - a T z) N) →
        ∫ z, several f z ∂N = ∑ σ, A σ * ∫ z, (several (G σ) z - a T z) ∂N := by
      intro N hN
      calc ∫ z, several f z ∂N = ∫ z, ∑ σ, A σ * (several (G σ) z - a T z) ∂N :=
            integral_congr_ae (ae_of_all _ fun z ↦ ex T z)
        _ = ∑ σ, ∫ z, A σ * (several (G σ) z - a T z) ∂N :=
            integral_finsetSum _ fun σ _ ↦ (hN σ).const_mul _
        _ = _ := Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
    rw [key _ fun σ ↦ (hT σ).1, key _ fun σ ↦ (hT σ).2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ mul_sub _ _ _

/-- Increasing or decreasing test functions determine smooth functions with compact support. -/
theorem bumpsFromTests : BumpsFromTests := by
  intro Θ J S _ _ _ _ l 𝒞 a M M' h𝒞 h
  refine agree_bumps_of_class (fun f hf ↦ ?_) h
  obtain ⟨c, F₁, F₀, -, h₁, h₀, e⟩ := exists_tests_of_bump hf
  rcases h𝒞 with h𝒞 | h𝒞
  · exact ⟨c, F₁, F₀, h𝒞 h₁, h𝒞 h₀, e⟩
  · have key : ∀ F : (S → ℝ) → ℝ, F ∈ tests S → (fun z ↦ 1 - F z) ∈ cotests S := by
      intro F hF
      change IsTest fun z ↦ 1 - (1 - F z)
      simp only [sub_sub_cancel]
      exact hF
    refine ⟨-c, fun z ↦ 1 - F₁ z, fun z ↦ 1 - F₀ z, h𝒞 (key _ h₁), h𝒞 (key _ h₀), fun z ↦ ?_⟩
    rw [e]
    ring

end FiniteRangeExclusion.Growth.Law
