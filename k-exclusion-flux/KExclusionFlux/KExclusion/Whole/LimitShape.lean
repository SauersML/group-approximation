/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Gap
public import KExclusionFlux.KExclusion.Whole.Conjugate
public import Mathlib.Analysis.Convex.Continuous

/-!
# The conjugate of the speed of K-exclusion, and back

`limitShape K x` is the supremum of `speed K ρ - x * ρ` over the densities `ρ` in `[0, K]`
(`isLUB_limitShape`).  It is a continuous function of `x` (`continuous_limitShape`), and the speed
is its conjugate (`isConjugate_limitShape`): on `[0, K]`

`speed K ρ = inf over all real x of limitShape K x + x * ρ`.

This is formula (2.8) of the paper by T. Seppäläinen that is quoted in `KExclusion/Whole/Conjugate`,
read in both directions.  There is no probability in this file.  What is used is that the speed is
concave, never negative, and at most the distance to the two ends of `[0, K]`
(`KExclusion/Price/Gap`).
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace KExclusionFlux.KExclusion.Whole

open Price (gap shape_speed le_gap gap_le convexOn_gap gap_eq_zero_iff gap_eq_zero_iff_mem
  coneLo coneLo_le_coneHi)

variable {K : ℕ} {ρ : ℝ}

/-- The function `g` for K-exclusion.  By `isLUB_limitShape` it is the supremum of
`speed K ρ - x * ρ` over the densities `ρ`. -/
noncomputable def limitShape (K : ℕ) (x : ℝ) : ℝ :=
  speed K ((K : ℝ) / 2) + gap (speed K) K ((K : ℝ) / 2) (-x) - (K : ℝ) / 2 * x

theorem half_mem (K : ℕ) : (K : ℝ) / 2 ∈ Icc (0 : ℝ) K := by
  have h : (0 : ℝ) ≤ K := K.cast_nonneg
  exact ⟨by linarith, by linarith⟩

theorem continuous_limitShape (K : ℕ) : Continuous (limitShape K) := by
  have h1 : Continuous (gap (speed K) K ((K : ℝ) / 2)) := continuousOn_univ.1
    ((convexOn_gap (shape_speed K) (half_mem K)).continuousOn isOpen_univ)
  exact (continuous_const.add (h1.comp continuous_neg)).sub (continuous_const.mul continuous_id)

/-- **Formula (2.8) for the speed.** -/
theorem isLUB_limitShape (K : ℕ) (x : ℝ) :
    IsLUB ((fun ρ ↦ speed K ρ - x * ρ) '' Icc (0 : ℝ) K) (limitShape K x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have h1 := le_gap (shape_speed K) hu ((K : ℝ) / 2) (-x)
    change speed K u - x * u ≤ limitShape K x
    unfold limitShape
    linarith
  · intro b hb
    have h1 : gap (speed K) K ((K : ℝ) / 2) (-x) ≤
        b - speed K ((K : ℝ) / 2) + (K : ℝ) / 2 * x := gap_le (half_mem K) fun u hu ↦ by
      have h2 : speed K u - x * u ≤ b := hb ⟨u, hu, rfl⟩
      linarith
    unfold limitShape
    linarith

theorem limitShape_le {x c : ℝ} (h : ∀ u ∈ Icc (0 : ℝ) K, speed K u - x * u ≤ c) :
    limitShape K x ≤ c := by
  refine (isLUB_limitShape K x).2 ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem speed_le_limitShape (hρ : ρ ∈ Icc (0 : ℝ) K) (x : ℝ) :
    speed K ρ ≤ limitShape K x + x * ρ := by
  have h1 : speed K ρ - x * ρ ≤ limitShape K x := (isLUB_limitShape K x).1 ⟨ρ, hρ, rfl⟩
  linarith

/-- At every density the infimum in the conjugate is attained: a concave function has a supporting
line inside the interval, and at the two ends the lines with the slopes `1` and `-1` do. -/
theorem exists_limitShape_le (hρ : ρ ∈ Icc (0 : ℝ) K) :
    ∃ x, limitShape K x + x * ρ ≤ speed K ρ := by
  have hS := shape_speed K
  rcases hρ.1.eq_or_lt with h0 | h0
  · refine ⟨1, ?_⟩
    have h1 : limitShape K 1 ≤ 0 := limitShape_le fun u hu ↦ by linarith [hS.le_left u hu]
    have h2 := hS.nonneg ρ hρ
    rw [← h0] at h2 ⊢
    linarith
  · rcases hρ.2.eq_or_lt with h3 | h3
    · refine ⟨-1, ?_⟩
      have h1 : limitShape K (-1) ≤ K := limitShape_le fun u hu ↦ by linarith [hS.le_right u hu]
      have h2 := hS.nonneg ρ hρ
      linarith
    · have hp : ρ ∈ Ioo (0 : ℝ) K := ⟨h0, h3⟩
      refine ⟨-coneLo (speed K) ρ, ?_⟩
      have h1 := (gap_eq_zero_iff hS hρ).1
        ((gap_eq_zero_iff_mem hS hp).2 ⟨le_rfl, coneLo_le_coneHi hS hp⟩)
      have h2 : limitShape K (-coneLo (speed K) ρ) ≤ speed K ρ + ρ * coneLo (speed K) ρ :=
        limitShape_le fun u hu ↦ by linarith [h1 u hu]
      linarith

/-- **The speed is the conjugate of `limitShape`.** -/
theorem isConjugate_limitShape (K : ℕ) : IsConjugate K (limitShape K) (speed K) := by
  intro ρ hρ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact speed_le_limitShape hρ y
  · intro b hb
    obtain ⟨x, hx⟩ := exists_limitShape_le hρ
    have h1 : b ≤ limitShape K x + x * ρ := hb ⟨x, rfl⟩
    exact h1.trans hx

end KExclusionFlux.KExclusion.Whole
