/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Triangulate

/-!
# The pieces of the complex of a finite presentation

`Triangulate` puts the complex `PC rel` of a finite presentation into the space `Ambient S R`.  Here
we list convex pieces of that space whose union is homotopy equivalent to `PC rel`
(`PiecesOfComplex`), and which meet each other in a very simple way.  The file `BoxPicture` finds
boxes in `ℝ⁵` that meet each other in the same way.  So `PC rel` is homotopy equivalent to a union
of boxes in `ℝ⁵`, whatever the number of letters and relators is.

* The triangle of a letter is cut into five segments, `arm (some (s, i))`.  The first and the last
  contain the base point.
* `flat e` is the segment `e`, made thicker in the directions of the discs.
* `inner q k` belongs to a piece `k` of the boundary of a disc: it is the part of the join of this
  piece with the segment that contains its image, up to three quarters of the way to the segment.
* `plate S r` is the flat middle of the disc of `r`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DegreeOneSelfMap.Construction.Cells

open Triangulate

/-- The corners of the triangle of a letter and two more points on the sides at the base point: the
values of `triLoop` at `0, 1/4, 1/2, 3/4, 7/8, 1`. -/
def knot : Fin 6 → ℝ × ℝ :=
  ![(0, 0), (1 / 4, 0), (1 / 2, 0), (1 / 4, 1 / 2), (1 / 8, 1 / 4), (0, 0)]

/-- The names of the pieces of the wedge: the base point and five segments for each letter. -/
abbrev Arm (S : Type) : Type := Option (S × Fin 5)

variable {S R : Type}

/-- The pieces of the wedge. -/
def arm [DecidableEq S] : Arm S → Set (S → ℝ × ℝ)
  | none => {0}
  | some (s, i) => (fun v ↦ (Pi.single s v : S → ℝ × ℝ)) ''
      segment ℝ (knot i.castSucc) (knot i.succ)

/-- Finitely many boxes `[lo k, hi k]` on the boundary of the square `‖p‖ ≤ 1`, at the place
`place k`.  They cover the boundary for every relator, and the boundary word maps each of them into
one piece of the wedge. -/
structure Sides [DecidableEq S] (rel : R → List (S × Bool)) where
  K : Type
  [fintypeK : Fintype K]
  place : K → R
  target : K → Arm S
  lo : K → ℝ × ℝ
  hi : K → ℝ × ℝ
  le : ∀ k, lo k ≤ hi k
  norm_eq : ∀ k, ∀ p ∈ Set.Icc (lo k) (hi k), ‖p‖ = 1
  bdry_mem : ∀ k, ∀ p ∈ Set.Icc (lo k) (hi k), bdry rel (place k) p ∈ arm (target k)
  cover : ∀ r p, ‖p‖ = 1 → ∃ k, place k = r ∧ p ∈ Set.Icc (lo k) (hi k)

attribute [instance] Sides.fintypeK

/-- The segment `e`, made thicker in the directions of the discs. -/
def flat [DecidableEq S] [Fintype R] (e : Arm S) : Set (Ambient S R) :=
  {z | (∀ r, ‖(z.2 r).2‖ ≤ (z.2 r).1) ∧ ∑ r, (z.2 r).1 ≤ 1 / 4 ∧
    ∃ x ∈ arm e, z.1 = (1 - ∑ r, (z.2 r).1) • x}

/-- The part of the join of a boundary piece with its segment that belongs to the disc. -/
def inner [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)} (q : Sides rel) (k : q.K) :
    Set (Ambient S R) :=
  {z | ∃ s x p, 0 ≤ s ∧ s ≤ 3 / 4 ∧ x ∈ arm (q.target k) ∧ p ∈ Set.Icc (q.lo k) (q.hi k) ∧
    z = join (q.place k) s x p}

/-- The names of all pieces. -/
abbrev Name [DecidableEq S] {rel : R → List (S × Bool)} (q : Sides rel) : Type := Arm S ⊕ (q.K ⊕ R)

/-- All pieces. -/
def piece [DecidableEq S] [DecidableEq R] [Fintype R] {rel : R → List (S × Bool)} (q : Sides rel) :
    Name q → Set (Ambient S R)
  | .inl e => flat e
  | .inr (.inl k) => inner q k
  | .inr (.inr r) => plate S r (Metric.closedBall 0 1)

end DegreeOneSelfMap.Construction.Cells
