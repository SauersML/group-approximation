/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Flatness of a connected union of segments at all places and scales: the statement

P. Jones (plane) and K. Okikiolu (all dimensions): for a connected set `Γ` of finite length, the
squares of the numbers that measure how far `Γ` is from a line, summed over all places and scales
with the scale as weight, are at most a constant times the length of `Γ`. Here `Γ` is a connected
finite union of segments. This file has only the definition and the statement.

The proof follows Section 3 of C. J. Bishop, *The traveling salesman theorem for Jordan curves*,
Adv. Math. 404 (2022): count the hyperplanes that meet `Γ` in two points far from each other.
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

/-- **The theorem of Jones and Okikiolu for finite unions of segments.** For each dimension `d` and
each `A` there is a constant `C` with the following property. Let `Γ` be a connected union of
finitely many segments `[a i, b i]`. Let `F` be a finite set of places `(j, q)`, where `j` is an
integer and `q` a point, such that two different places with the same `j` have distance at least
`2 ^ j`. Then the sum over `F` of `β ^ 2 * 2 ^ j` is at most `C` times the sum of the lengths of the
segments, where `β` measures `Γ` in the ball of radius `A * 2 ^ j` around `q` in units of `2 ^ j`.
The constant depends on `d` and `A` only. The set `Γ` may be empty; then both sides are `0`. -/
def JonesOkikiolu : Prop :=
  ∀ (d : ℕ) (A : ℝ), ∃ C : ℝ, ∀ (n : ℕ) (a b : Fin n → EuclideanSpace ℝ (Fin d)),
    IsPreconnected (⋃ i, segment ℝ (a i) (b i)) →
    ∀ F : Finset (ℤ × EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x ≠ y → (2 : ℝ) ^ x.1 ≤ dist x.2 y.2) →
      ∑ x ∈ F, beta (⋃ i, segment ℝ (a i) (b i)) x.2 (A * 2 ^ x.1) (2 ^ x.1) ^ 2 * 2 ^ x.1 ≤
        C * ∑ i, dist (a i) (b i)

end LightRoadNetworks
