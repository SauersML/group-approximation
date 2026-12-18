/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Defs

/-!
# Further statements about the two walks

The weaker lower bound with a logarithm, the upper bound of order `n ^ (3/2)`, and the
branch-rotation chain as a matrix of exchanges: one cluster is taken out and another one is put in.
`Literal.lean` proves that this matrix is `cutAndGlue n` for `n ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter

/-- For all large `n` the flip walk on the triangulations of the polygon with `n` corners has a
relaxation time of at least `c * n ^ (3/2) * log n`. -/
def SlowerThanThreeHalves : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ relaxationTime (walk n)

/-- There are `c > 0` and `ε > 0` such that for all large `n` the flip walk on the triangulations of
the polygon with `n` corners has a relaxation time of at least `c * n ^ (3/2 + ε)`. -/
def SlowerByAPower : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (walk n)

/-- The upper bound that the problem asks for, for this walk: the relaxation time is at most of order
`n ^ (3/2)`. -/
def AtMostThreeHalves : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, relaxationTime (walk n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

/-- `T'` arises from `T` by one exchange: one cluster is taken out and another one is put in. -/
def IsExchange {n : ℕ} (T T' : Cladogram n) : Prop :=
  (T.1 \ T'.1).card = 1 ∧ (T'.1 \ T.1).card = 1

open Classical in
/-- The transition matrix of the branch-rotation chain. Each exchange has the probability
`3 / (8 (n - 1))`; with the remaining probability nothing changes. -/
noncomputable def rotation (n : ℕ) : Matrix (Cladogram n) (Cladogram n) ℝ := fun T T' =>
  if T = T' then 1 - ∑ T'', if IsExchange T T'' then 3 / (8 * ((n : ℝ) - 1)) else 0
  else if IsExchange T T' then 3 / (8 * ((n : ℝ) - 1)) else 0

/-- For all large `n` the branch-rotation chain on the cladograms with `n` leaves has a relaxation
time of at least `c * n ^ (3/2) * log n`. -/
def RotationSlowerThanThreeHalves : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ relaxationTime (rotation n)

/-- There are `c > 0` and `ε > 0` such that for all large `n` the branch-rotation chain on the
cladograms with `n` leaves has a relaxation time of at least `c * n ^ (3/2 + ε)`. -/
def RotationSlowerByAPower : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (rotation n)

/-- The upper bound that the problem asks for, for this chain: the relaxation time is at most of order
`n ^ (3/2)`. -/
def RotationAtMostThreeHalves : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, relaxationTime (rotation n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

/-- For all large `n` the cut-and-glue chain on the cladograms with `n` leaves has a relaxation time
of at least `c * n ^ (3/2) * log n`. -/
def CutAndGlueSlowerThanThreeHalves : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ relaxationTime (cutAndGlue n)

/-- There are `c > 0` and `ε > 0` such that for all large `n` the cut-and-glue chain on the
cladograms with `n` leaves has a relaxation time of at least `c * n ^ (3/2 + ε)`. -/
def CutAndGlueSlowerByAPower : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (cutAndGlue n)

/-- The upper bound that the problem asks for, for this chain: the relaxation time is at most of order
`n ^ (3/2)`. -/
def CutAndGlueAtMostThreeHalves : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, relaxationTime (cutAndGlue n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

end SlowWalksOnTriangulations
