/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Nets, places and flatness: the shared definitions

A place is a pair `(j, q)` of an integer `j` and a point `q`. Its scale is `2 ^ j`.

* `beta Γ q r D` measures how far the set `Γ` is from a line in the ball of radius `r` around `q`.
* `IsNet P N`: the sets `N j` are nets in the finite set `P`, with distances about `2 ^ j`.
* `netCount N l x` and `Crowded N C₀ k x`: how many net points there are near a place.
* `Sep S r`: different points of `S` have distance at least `r`. Such a set has only boundedly many
  points in a ball of radius `K * r` (`exists_card_le_of_sep`).
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks

/-- `beta Γ q r D` is the smallest `b ≥ 0` for which there is a line such that every point of `Γ` in
the closed ball of radius `r` around `q` has distance at most `b * D` from the line. The line is
`{p + t • v | t : ℝ}` with a unit vector `v`. "Smallest" is an infimum; it is `0` if `d = 0`, where
there is no line. -/
noncomputable def beta {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d))
    (r D : ℝ) : ℝ :=
  sInf {b : ℝ | 0 ≤ b ∧ ∃ p v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
    ∀ x ∈ Γ ∩ closedBall q r, ∃ t : ℝ, dist x (p + t • v) ≤ b * D}

section Nets

variable {d : ℕ}

/-- `N` is a decreasing sequence of nets in the finite set `P`: `N j` is a subset of `P` that gets
smaller when `j` grows, it is all of `P` for all small `j`, different points of `N j` have distance
at least `2 ^ j`, and every point of `P` has a point of `N j` within distance `2 ^ (j + 1)`. -/
structure IsNet (P : Finset (EuclideanSpace ℝ (Fin d)))
    (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) : Prop where
  subset : ∀ j, N j ⊆ P
  anti : ∀ i j, i ≤ j → N j ⊆ N i
  eq_of_small : ∃ j₀, ∀ j ≤ j₀, N j = P
  separated : ∀ j, ∀ x ∈ N j, ∀ y ∈ N j, x ≠ y → (2 : ℝ) ^ j ≤ dist x y
  dense : ∀ j, ∀ x ∈ P, ∃ y ∈ N j, dist x y ≤ 2 ^ (j + 1)

/-- The number of points of `N l` in the closed ball of radius `16 * 2 ^ j` around `q`, for a place
`x = (j, q)`. -/
noncomputable def netCount (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (l : ℤ)
    (x : ℤ × EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((N l).filter fun y ↦ dist y x.2 ≤ 16 * 2 ^ x.1).card

/-- The place `x = (j, q)` is crowded at depth `k`, with the constant `C₀`: the number of points of
`N (j - k)` near `q`, times their distance `2 ^ (j - k)`, is more than `C₀ * 2 ^ j`. -/
def Crowded (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) (k : ℕ)
    (x : ℤ × EuclideanSpace ℝ (Fin d)) : Prop :=
  C₀ * 2 ^ x.1 < netCount N (x.1 - k) x * 2 ^ (x.1 - k)

/-- Places on the nets are far from each other: two different places of the same scale `2 ^ j` have
distance at least `2 ^ j`. -/
theorem IsNet.le_dist {P : Finset (EuclideanSpace ℝ (Fin d))}
    {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))} (h : IsNet P N)
    {x y : ℤ × EuclideanSpace ℝ (Fin d)} (hx : x.2 ∈ N x.1) (hy : y.2 ∈ N y.1) (hxy : x.1 = y.1)
    (hne : x ≠ y) : (2 : ℝ) ^ x.1 ≤ dist x.2 y.2 := by
  rw [← hxy] at hy
  exact h.separated x.1 x.2 hx y.2 hy fun e => hne (Prod.ext hxy e)

end Nets

section Separated

/-- Different points of `S` have distance at least `r`. -/
def Sep {E : Type*} [MetricSpace E] (S : Finset E) (r : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A ball of radius `K * D` has at most `C` points with mutual distances at least `D`, where `C`
does not depend on `D`. -/
theorem exists_card_le_of_sep (K : ℝ) :
    ∃ C : ℕ, ∀ D : ℝ, 0 < D → ∀ (q : E) (S : Finset E), (∀ x ∈ S, dist x q ≤ K * D) → Sep S D →
      S.card ≤ C := by
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : E) K).finite_cover_balls
    (e := 1 / 2) (by norm_num)
  refine ⟨ht.toFinset.card, fun D hD q S h1 h2 => ?_⟩
  have key : ∀ x ∈ S, ∃ c ∈ ht.toFinset, dist (D⁻¹ • (x - q)) c < 1 / 2 := by
    intro x hx
    have h3 : D⁻¹ • (x - q) ∈ closedBall (0 : E) K := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hD.le, ← dist_eq_norm]
      refine (inv_mul_le_iff₀ hD).2 ?_
      rw [mul_comm]
      exact h1 x hx
    obtain ⟨c, hc, h4⟩ := mem_iUnion₂.1 (hcov h3)
    exact ⟨c, ht.mem_toFinset.2 hc, mem_ball.1 h4⟩
  choose! c hc hd using key
  refine Finset.card_le_card_of_injOn c hc ?_
  intro x hx y hy hxy
  by_contra hne
  have hx' := Finset.mem_coe.1 hx
  have hy' := Finset.mem_coe.1 hy
  have h5 : dist (D⁻¹ • (x - q)) (D⁻¹ • (y - q)) < 1 := by
    have h6 := hd x hx'
    have h7 := hd y hy'
    rw [← hxy] at h7
    have h8 := dist_triangle_right (D⁻¹ • (x - q)) (D⁻¹ • (y - q)) (c x)
    linarith
  rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hD.le, dist_sub_right] at h5
  have h9 := (inv_mul_lt_iff₀ hD).1 h5
  rw [mul_one] at h9
  exact absurd (h2 x hx' y hy' hne) (not_le.2 h9)

end Separated

end LightRoadNetworks
