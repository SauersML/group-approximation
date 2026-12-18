import Mathlib
import GroupApproximation.Growth.Rings.Defs

/-!
# The mean height as a function of the steps of the start: statements

Heights on the sites `0, 1, 2, ...` start at `0` at the site `0`, and the step from `k` to `k + 1`
goes up if `k ∈ A` and down otherwise. So a start is a finite set `A` of steps up. A minimum at
the site `j + 1` rises by two if the steps `j` and `j + 1` change from down, up to up, down (`rise
j`), and a maximum falls if they change back (`fall j`). In the exclusion process with the rates
`1 + c` and `c`, minima rise at rate `1 + c` and maxima fall at rate `c`.

`MeanHeightBends`: for every `c ≥ 0` the mean height at a fixed site and a fixed time is
submodular in the start, for the union and the intersection of the sets of steps up. In particular
a second step up adds at most as much if other steps already go up.

`FourCorners`: so of the four starts that are made of the left and the right half of two starts,
one above the other in the sense of `B ⊆ A`, the two mixed ones have together at least the mean
height of the two others.

What is left out: the height at the site `0` never moves, and only the finitely many sites
`site i + 1` have clocks (if `site` takes a value several times, the rates there add up). Starts
with independent steps, for which the mixed starts are two corners and the two others the lines
through them, explain the name and are not part of the theorem.

For `c = 0` this holds for every single outcome of the clocks, because then heights commute with
minima. For `c > 0` it is proved here for the mean. Balázs and Seppäläinen derive bounds for
exclusion processes from a property of this kind, for couplings of second class particles
(arXiv:0806.0829).
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

/-- The number of steps up before the site `x`. -/
def ahead (A : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ k ∈ range x, if k ∈ A then 1 else 0

/-- The height at the site `x`. -/
def height (A : Finset ℕ) (x : ℕ) : ℝ :=
  2 * ahead A x - x

/-- If there is a minimum at the site `j + 1`, it rises. -/
def rise (j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if j ∉ A ∧ j + 1 ∈ A then insert j (A.erase (j + 1)) else A

/-- If there is a maximum at the site `j + 1`, it falls. -/
def fall (j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if j ∈ A ∧ j + 1 ∉ A then insert (j + 1) (A.erase j) else A

/-- The exclusion process at the sites `site i + 1`: minima rise at rate `1 + c`, maxima fall at
rate `c`. -/
def exclusion {J : Type*} (site : J → ℕ) (c : ℝ) : Rings (Finset ℕ) (J ⊕ J) where
  rate := Sum.elim (fun _ ↦ 1 + c) fun _ ↦ c
  move := Sum.elim (fun i ↦ rise (site i)) fun i ↦ fall (site i)

/-- `w` grows with the heights, and it is submodular in the set of the steps up. -/
structure Bent (w : Finset ℕ → ℝ) : Prop where
  mono : ∀ A B, (∀ x, ahead A x ≤ ahead B x) → w A ≤ w B
  sub : ∀ A B, w (A ∪ B) + w (A ∩ B) ≤ w A + w B

/-- The exclusion process keeps the class `Bent`. -/
def StaysBent : Prop :=
  ∀ ⦃J : Type⦄ [Fintype J] (site : J → ℕ) ⦃c t : ℝ⦄ ⦃w : Finset ℕ → ℝ⦄, 0 ≤ c → 0 ≤ t →
    (exclusion site c).Tame w → Bent w → Bent ((exclusion site c).semi t w)

/-- **The mean height is submodular in the steps of the start.** -/
def MeanHeightBends : Prop :=
  ∀ ⦃J : Type⦄ [Fintype J] (site : J → ℕ) ⦃c t : ℝ⦄ (x : ℕ) (A B : Finset ℕ), 0 ≤ c → 0 ≤ t →
    (exclusion site c).semi t (height · x) (A ∪ B) +
        (exclusion site c).semi t (height · x) (A ∩ B) ≤
      (exclusion site c).semi t (height · x) A + (exclusion site c).semi t (height · x) B

/-- The start with the steps of `A` before the site `m` and those of `B` from there on. -/
def mix (m : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  {k ∈ A | k < m} ∪ {k ∈ B | m ≤ k}

/-- **Two lines against two corners.** -/
def FourCorners : Prop :=
  ∀ ⦃J : Type⦄ [Fintype J] (site : J → ℕ) ⦃c t : ℝ⦄ (m x : ℕ) ⦃A B : Finset ℕ⦄, B ⊆ A →
    0 ≤ c → 0 ≤ t →
    (exclusion site c).semi t (height · x) A + (exclusion site c).semi t (height · x) B ≤
      (exclusion site c).semi t (height · x) (mix m A B) +
        (exclusion site c).semi t (height · x) (mix m B A)

end GroupApproximation.Growth.Exact
