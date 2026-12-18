/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Boxes
public import KExclusionFlux.KExclusion.Numbers.Moments

/-!
# K-exclusion: how far the heights are from a straight line

K-exclusion starts from the straight heights `line u`.  At a later time the difference of the
heights at two places with the distance `k` is still `u * k`, up to an error of at most about `√k`.

* `Rough K s T Z u C`: in the box `s` this holds for the second and the fourth moment of the error,
  with the constant `C`, for all times up to `T`, all places up to `Z` and all distances up to `Z`.
* `exists_eventually_rough`: for a whole number `K` there is one constant for all slopes `u`, all
  times and all distances, with which every large box is rough in this sense.

This is `Numbers.distance_moments` for the powers two and four, for finitely many places and
distances at once.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

/-- In the box `s`, for all times up to `T` and all places and distances up to `Z`: the difference
of two heights deviates from `u * k` by at most about the square root of the distance `k`, in the
second and in the fourth moment. -/
def Rough (K : ℝ) (s : Finset ℤ) (T : ℝ) (Z : ℕ) (u C : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : ℤ, |z| ≤ Z → ∀ k : ℕ, 1 ≤ k → k ≤ Z →
    (box K s).semi t (fun g ↦ |g (z + k) - g z - u * k| ^ 2) (line u) ≤ C * k ∧
      (box K s).semi t (fun g ↦ |g (z + k) - g z - u * k| ^ 4) (line u) ≤ C * (k : ℝ) ^ 2

/-- **Every large box is rough**, with one constant for all slopes, times and distances. -/
theorem exists_eventually_rough (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → u ≤ K →
    ∀ (T : ℝ) (Z : ℕ), ∀ᶠ n : ℕ in atTop, Rough K (wide n) T Z u C := by
  obtain ⟨C₂, hC₂, h₂⟩ := Numbers.distance_moments K 2
  obtain ⟨C₄, -, h₄⟩ := Numbers.distance_moments K 4
  refine ⟨max C₂ C₄ + 1, add_nonneg (hC₂.trans (le_max_left _ _)) zero_le_one,
    fun u hu huK T Z ↦ ?_⟩
  -- finitely many places and distances: one size of the box does for all of them
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc (-(Z : ℤ)) Z, ∀ k ∈ Set.Icc 1 Z,
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (box (K : ℝ) (wide n)).semi t (fun g ↦ |g (z + k) - g z - u * k| ^ 2) (line u) ≤
            C₂ * √(k : ℝ) ^ 2 + 1 ∧
          (box (K : ℝ) (wide n)).semi t (fun g ↦ |g (z + k) - g z - u * k| ^ 4) (line u) ≤
            C₄ * √(k : ℝ) ^ 4 + 1 := by
    refine (eventually_all_finite (Set.finite_Icc _ _)).2 fun z _ ↦
      (eventually_all_finite (Set.finite_Icc _ _)).2 fun k hk ↦ ?_
    obtain ⟨m₂, hm₂⟩ := h₂ hu huK T z hk.1 (zero_lt_one : (0 : ℝ) < 1)
    obtain ⟨m₄, hm₄⟩ := h₄ hu huK T z hk.1 (zero_lt_one : (0 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop (max m₂ m₄).toNat] with n hn t ht
    have hn' : max m₂ m₄ ≤ (n : ℤ) := Int.toNat_le.1 hn
    exact ⟨hm₂ n ((le_max_left _ _).trans hn') t ht, hm₄ n ((le_max_right _ _).trans hn') t ht⟩
  filter_upwards [h₁] with n hn
  intro t ht z hz k hk hkZ
  obtain ⟨a₂, a₄⟩ := hn z (Set.mem_Icc.2 (abs_le.1 hz)) k ⟨hk, hkZ⟩ t ht
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ k := zero_le_one.trans hk₁
  have hk₂ : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
  have e₂ : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk₀
  have e₄ : √(k : ℝ) ^ 4 = (k : ℝ) ^ 2 := by
    have e₅ : √(k : ℝ) ^ 4 = (√(k : ℝ) ^ 2) ^ 2 := by ring
    rw [e₅, e₂]
  rw [e₂] at a₂
  rw [e₄] at a₄
  have b₂ : C₂ * (k : ℝ) ≤ max C₂ C₄ * k := mul_le_mul_of_nonneg_right (le_max_left _ _) hk₀
  have b₄ : C₄ * (k : ℝ) ^ 2 ≤ max C₂ C₄ * (k : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  constructor
  · rw [add_mul, one_mul]
    linarith
  · rw [add_mul, one_mul]
    linarith

end KExclusionFlux.KExclusion
