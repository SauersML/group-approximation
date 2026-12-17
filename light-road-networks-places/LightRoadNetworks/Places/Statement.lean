/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Nets

/-!
# Where roads are built: the statement

`P` is a finite set of points in `ℝ ^ d`, joined by segments that form a connected set `Γ` of total length `M`. The nets
`N j` in `P` are given. A pair of class `j` consists of two points of the fine net `N (j - m)` whose distance is between
`2 ^ j` and `2 ^ (j + 1)`. To each pair `a`, `b` belongs a place `(j, q a b)` near `a`.

The statement says that roads have to be built only at the places of a finite set `I`, whose scales `2 ^ j` add up to at
most `C * M / ε`. Every pair is joined by a chain of pairs whose places are in `I`, and the detour of this chain is at most
`C * ε` times the distance.

The set `I` has the places where `Γ` is not flat, the places with a gap, and the places where the bends of smaller scales
have added up. That these sums are small follows from the theorem of Jones and Okikiolu, which is a hypothesis here. The
plan to build where the set is not flat and where bends have added up is due to J. Azzam and R. Schul.

This file has only definitions and the statement. The definitions `beta` and `IsNet` are in `LightRoadNetworks/Nets.lean`.
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks

variable {d : ℕ}

/-- The ordered pair `a`, `b` is a pair of class `j`: both points are in the net `N (j - m)`, and
`2 ^ j ≤ dist a b < 2 ^ (j + 1)`. Pairs are ordered: the points `q a b` and `q b a` below may be different. -/
structure IsPair (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (m j : ℤ) (a b : EuclideanSpace ℝ (Fin d)) : Prop where
  left_mem : a ∈ N (j - m)
  right_mem : b ∈ N (j - m)
  le_dist : (2 : ℝ) ^ j ≤ dist a b
  dist_lt : dist a b < 2 ^ (j + 1)

/-- `HopRoute N m q I a b l`: one comes from `a` to `b` by finitely many hops, at least one, whose lengths add up to `l`.
Each hop goes from `x` to `y` for a pair `x`, `y` of some class `j` whose place `(j, q x y)` is in `I`. -/
inductive HopRoute (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (m : ℤ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Finset (ℤ × EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → Prop
  | hop {j : ℤ} {a b : EuclideanSpace ℝ (Fin d)} (h : IsPair N m j a b) (hI : (j, q a b) ∈ I) :
      HopRoute N m q I a b (dist a b)
  | trans {a b c : EuclideanSpace ℝ (Fin d)} {l l' : ℝ} (h : HopRoute N m q I a b l) (h' : HopRoute N m q I b c l') :
      HopRoute N m q I a c (l + l')

/-- **Where roads are built.** For each dimension `d` and each `CJ` there are `ε₀ > 0` and `C` with the following property.
Let `N` be a decreasing sequence of nets in the finite set `P`. Let `Γ` be a connected union of finitely many segments
`[a i, b i]` between points of `P` that contains `P`, and `M` the sum of their lengths. Suppose that

* no segment is strictly the longest side of a triangle whose third corner is in `P` (this holds for the edges of a
  shortest tree on `P`);
* for every finite set `F` of places `(j, x)` with `x` in `N j`, the sum over `F` of `β ^ 2 * 2 ^ j` is at most `CJ * M`,
  where `β` measures `Γ` in the ball of radius `1000 * 2 ^ j` around `x` in units of `2 ^ j` (this is the theorem of Jones
  and Okikiolu).

Let `0 < ε ≤ ε₀` and `2 ^ (-m) ≤ ε / 8`. For each pair `a`, `b` of class `j` let `q a b` be a point of `N j` within `2 * 2 ^ j`
of `a`. Then there is a finite set `I` of places, whose scales `2 ^ j` add up to at most `C * M / ε`, such that each pair
`x`, `y` of any class is joined by a chain of hops with places in `I` whose length is at most `(1 + C * ε) * dist x y`. -/
def PlacesForRoads : Prop :=
  ∀ (d : ℕ) (CJ : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ,
    ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))), IsNet P N →
    ∀ (n : ℕ) (a b : Fin n → EuclideanSpace ℝ (Fin d)), (∀ i, a i ∈ P) → (∀ i, b i ∈ P) →
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ i, segment ℝ (a i) (b i) →
      IsPreconnected (⋃ i, segment ℝ (a i) (b i)) →
      (∀ i, ∀ v ∈ P, dist (a i) (b i) ≤ max (dist (a i) v) (dist v (b i))) →
      (∀ F : Finset (ℤ × EuclideanSpace ℝ (Fin d)), (∀ x ∈ F, x.2 ∈ N x.1) →
        ∑ x ∈ F, beta (⋃ i, segment ℝ (a i) (b i)) x.2 (1000 * 2 ^ x.1) (2 ^ x.1) ^ 2 * 2 ^ x.1 ≤
          CJ * ∑ i, dist (a i) (b i)) →
    ∀ (ε : ℝ) (m : ℤ), 0 < ε → ε ≤ ε₀ → (2 : ℝ) ^ (-m) ≤ ε / 8 →
    ∀ q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ j x y, IsPair N m j x y → q x y ∈ N j ∧ dist x (q x y) ≤ 2 * 2 ^ j) →
    ∃ I : Finset (ℤ × EuclideanSpace ℝ (Fin d)), (∀ x ∈ I, x.2 ∈ N x.1) ∧
      ∑ x ∈ I, (2 : ℝ) ^ x.1 ≤ C * ε⁻¹ * ∑ i, dist (a i) (b i) ∧
      ∀ j x y, IsPair N m j x y → ∃ l : ℝ, HopRoute N m q I x y l ∧ l ≤ (1 + C * ε) * dist x y

end LightRoadNetworks
