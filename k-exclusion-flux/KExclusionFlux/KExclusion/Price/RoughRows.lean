/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Boxes

/-!
# Rows of K-exclusion are rough: statement

This file contains one definition only.  Nothing is proved here.

Start with the straight heights of the slope `p`, with `0 < p < K`, and wait for a long time.  Then
look at two places at the distance `l`.  The difference of their heights has the mean `p * l`.
`RoughRows K p` says: its variance is at least `l ^ (1 - ε)`, for every `ε > 0` and every large `l`,
if the time is large enough, depending on `l`, and the box is large enough, depending on both.  Only
whole numbers are asked for as times; that is enough where this statement is used.

In terms of the particles: the number of particles on `l` neighbouring places fluctuates at least
almost like the number of heads in `l` throws of a coin.  The proof uses the noise that fresh places
bring in where two families of best ways meet.  It is needed only for a density at which the flux
has no derivative (`KExclusion/Reduce`).  All parts come together in `KExclusion/Whole/NoCorners`.

*Credits.*  The plan, two families with a handicap and fresh randomness between them, is
S. Armstrong's (hexagon:2612.02098, 14 December 2026), for first passage percolation.  Fresh
randomness along the border between two pasts, with a handicap, is also in a text by H.-G. Kwak and
Y. Zong (2026), for directed paths.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

/-- **The rows are rough:** after a long time the heights at two places at the distance `l` differ
by `p * l` up to an error whose mean square is at least `l ^ (1 - ε)`. -/
def RoughRows (K p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    (l : ℝ) ^ (1 - ε) ≤
      (box K (wide n)).semi N (fun h ↦ (h l - h 0 - p * l) ^ 2) (line p)

end KExclusionFlux.KExclusion.Price
