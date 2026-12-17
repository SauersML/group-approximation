/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadsCrowded.Nets

/-!
# Crowded places: the statement

`P` is a finite set of points in `ℝ ^ d` and `K` a compact connected set that contains `P`. Around some points and at
some scales `P` is crowded: there the points of `P` cannot be joined by a set whose length is of the order of the scale.
The two statements say that such places are paid for by the length of `K`: the first bounds the number of net points in
them, the second the number of boxes in which roads of the network can start or end.

A place is a pair `(j, q)` of an integer `j` and a point `q` of the net `N j`; its scale is `2 ^ j`.

This file has only definitions and the statement.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace LightRoadNetworks

variable {d : ℕ}

/-- The number of the box that contains `y`, in the tiling of space by half-open boxes whose sides are parallel to the
vectors of the orthonormal basis `b`. The side along `b o` is `h`, all other sides are `s`. -/
noncomputable def boxIndex (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) (h s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊inner ℝ (b i) y / if i = o then h else s⌋

/-- This set contains all boxes in which a road at the place `q` of scale `D` starts or ends. It has the pairs `(w, z)` of a
direction `w` in `V` and a box `z` of the tiling that belongs to `w`, for which there are two points `a`, `b` of `P`,
both within `4 * D` of `q` and with `D ≤ dist a b < 2 * D`, such that the unit vector from `a` to `b` is within `φ` of `w`
and `a` or `b` lies in the box `z`. The boxes have length `h` along `w` and width `s` across `w`. "Within `φ`" means the
distance of the two unit vectors, not the angle between them. -/
def roadBoxes (P V : Finset (EuclideanSpace ℝ (Fin d)))
    (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d)
    (φ h s D : ℝ) (q : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ)) :=
  {t | t.1 ∈ V ∧ ∃ a ∈ P, ∃ b ∈ P, dist a q ≤ 4 * D ∧ dist b q ≤ 4 * D ∧ D ≤ dist a b ∧ dist a b < 2 * D ∧
    ‖t.1 - (dist a b)⁻¹ • (b - a)‖ ≤ φ ∧
    (t.2 = boxIndex (frame t.1) o h s a ∨ t.2 = boxIndex (frame t.1) o h s b)}

/-- **Crowded places are paid for by the length.** For each dimension `d ≥ 3` there is a constant `C₀ > 0` for which two
bounds hold. In both, `P` is a finite set, `N` a decreasing sequence of nets in `P`, and `K` a compact connected set that
contains `P` and has length (one-dimensional Hausdorff measure) at most `M`. The constants do not depend on these.

*First bound.* There is `C` such that for every depth `k` and every finite set `F` of places `(j, q)` that are crowded at
depth `k`: the sum over `F` of the number of points of `N (j - k)` near `q`, times `2 ^ (j - k)`, is at most
`C * (k + 6) * M`.

*Second bound.* For all small `c₁ > 0` there is `C` such that the following holds for every natural number `i` and every
`φ` with `0 < φ < 2`. At the scale `2 ^ j` the boxes have length `h = c₁ * 2 ^ (-i) * 2 ^ j` and width `s = φ * h`. Let `k` be
the depth that belongs to this width: `2 * 2 ^ (j - k) ≤ s < 4 * 2 ^ (j - k)`; it does not depend on `j`. Let `V` be a finite
set of unit vectors with mutual distances (not angles) at least `φ`; a maximal set of this kind has a vector within `φ` of
each unit vector. For each `w` in `V` let `frame w` be an orthonormal basis with `w` at the place `o`. Then for every finite
set `F` of places that are crowded at depth `k`, the sum over `F` of `h` times the number of road boxes is at most
`C * (1 + i) * φ ^ (-d) * M`. -/
def CrowdedPlaces : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C₀ : ℝ, 0 < C₀ ∧
    (∃ C : ℝ, ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))), IsNet P N →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → IsConnected K → (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
      ∀ M : ℝ, 0 ≤ M → μH[1] K ≤ ENNReal.ofReal M →
      ∀ (k : ℕ) (F : Finset (ℤ × EuclideanSpace ℝ (Fin d))), (∀ x ∈ F, x.2 ∈ N x.1 ∧ Crowded N C₀ k x) →
        ∑ x ∈ F, (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k) ≤ C * (k + 6) * M) ∧
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ →
      ∃ C : ℝ, ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))), IsNet P N →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → IsConnected K → (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
      ∀ M : ℝ, 0 ≤ M → μH[1] K ≤ ENNReal.ofReal M →
      ∀ (i : ℕ) (φ : ℝ), 0 < φ → φ < 2 →
      ∀ k : ℕ, 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ φ * (c₁ * 2 ^ (-(i : ℤ))) →
        φ * (c₁ * 2 ^ (-(i : ℤ))) < 4 * (2 : ℝ) ^ (-(k : ℤ)) →
      ∀ V : Finset (EuclideanSpace ℝ (Fin d)), (∀ w ∈ V, ‖w‖ = 1) → (∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w) →
      ∀ (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d),
        (∀ w ∈ V, frame w o = w) →
      ∀ F : Finset (ℤ × EuclideanSpace ℝ (Fin d)), (∀ x ∈ F, x.2 ∈ N x.1 ∧ Crowded N C₀ k x) →
        ∑ x ∈ F, c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 *
          ((roadBoxes P V frame o φ (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) (φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1)) (2 ^ x.1)
            x.2).ncard : ℝ) ≤
          C * (1 + i) * (φ ^ d)⁻¹ * M

end LightRoadNetworks
