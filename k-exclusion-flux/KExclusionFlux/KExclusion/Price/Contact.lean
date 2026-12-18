/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs
public import KExclusionFlux.KExclusion.Price.Gap

/-!
# Two families of ways, their border, and contacts: definitions and statements

This file contains definitions only.  Nothing is proved here.  The definitions with capital letters
at the end are statements, the parts of the proof that rows of K-exclusion are rough.

A step to the right costs `K - p` and a step to the left costs `p`, with `0 < p < K`.  At the end,
after `N` units of time, every place costs nothing.

* `flat K p ω m n x`: the least price of a way that is at `x` at the time `m` and goes on for `n`
  units of time, to any place.  As a function of `x` it has the law of the heights minus
  `(K - p) * x`, for the straight start of the slope `K - p`, after `n` units of time.
* Two families of ways start at the time `0`, the first one at the place `0`, the second one at the
  place `l`, with a handicap `c`.  `IsBorder K p ω l c k z`: at the time `k` the first family
  reaches the place `z` at a lower price than the second one, and `z + 1` not.  If `0 ≤ l`, there is
  at most one such place `z`, since the difference of the two prices is monotone in the place.
* `Contact K p ω l c N h k`: at the time `k` there is a border, and the best way of the first family
  over the border costs at most `h` more than the best way of both families.
* `MeetsAt K p ω l N t`: some place lies at the time `t` on a best way from `0` and on a best way
  from `l`.

*The statements.*

* `EarlyMeeting`: for places `l ≤ L` the two families have met at the time `L ^ A`, with
  probability close to one, wherever the end `N` is after the time `2 * L ^ A`.
* `FewContacts`: integrate the number of times `k < L ^ A` with a contact over all handicaps `c`.
  The mean is at most `C * L ^ ε * exp (b * h)`, for every `b > 0` and `ε > 0` and every allowance
  `h` with `h₁ ≤ h ≤ B * log L`.
* `TypicalPrices`: prices are close to their means, up to an exponentially small probability.
* `ShortWays`: a best way doesn't go farther than a constant times `R` in `R` units of time, up to a
  probability smaller than every power of `R`.

The number of contacts is needed since fresh places next to the border make ways cheaper only where
the two families meet, and there only if prices near this place are typical.  The plan is that of
S. Armstrong, hexagon:2612.02098, for first passage percolation; H.-G. Kwak and Y. Zong have a
similar one for directed paths.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-- The least price of a way from the place `x` at the time `m`, through `n` units of time, to any
place. -/
noncomputable def flat (K p : ℝ) (ω : Blocks) (m n : ℕ) (x : ℤ) : ℝ :=
  ⨅ y : ℤ, price (K - p) p Set.univ ω m n x y

/-- At the time `k` the place `z` is the last one that the first family, from the place `0`, reaches
at a lower price than the second one, from the place `l` with the handicap `c`. -/
def IsBorder (K p : ℝ) (ω : Blocks) (l : ℤ) (c : ℝ) (k : ℕ) (z : ℤ) : Prop :=
  price (K - p) p Set.univ ω 0 k 0 z < price (K - p) p Set.univ ω 0 k l z + c ∧
    price (K - p) p Set.univ ω 0 k l (z + 1) + c ≤ price (K - p) p Set.univ ω 0 k 0 (z + 1)

/-- At the time `k` the way over the border costs at most `h` more than the best way. -/
def Contact (K p : ℝ) (ω : Blocks) (l : ℤ) (c : ℝ) (N : ℕ) (h : ℝ) (k : ℕ) : Prop :=
  ∃ z, IsBorder K p ω l c k z ∧
    price (K - p) p Set.univ ω 0 k 0 z + flat K p ω k (N - k) z ≤
      min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) + h

/-- Some place lies at the time `t` on a best way from `0` and on a best way from `l`. -/
def MeetsAt (K p : ℝ) (ω : Blocks) (l : ℤ) (N t : ℕ) : Prop :=
  ∃ y, price (K - p) p Set.univ ω 0 t 0 y + flat K p ω t (N - t) y = flat K p ω 0 N 0 ∧
    price (K - p) p Set.univ ω 0 t l y + flat K p ω t (N - t) y = flat K p ω 0 N l

/-! ### The statements -/

/-- **Early meeting.**  Two families that start at the distance at most `L` have met at the time
`L ^ A`. -/
def EarlyMeeting (K p : ℝ) : Prop :=
  ∃ A : ℕ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ l : ℕ, l ≤ L → ∀ N : ℕ, 2 * L ^ A ≤ N →
    blockLaw.real {ω | ¬ MeetsAt K p ω l N (L ^ A)} ≤ δ

/-- **Few contacts.**  For all handicaps together, the mean number of times before `L ^ A` with a
contact of the allowance `h` is at most `C * L ^ ε * exp (b * h)`, for `h₁ ≤ h ≤ B * log L`. -/
def FewContacts (K p : ℝ) : Prop :=
  ∀ (A : ℕ) (b ε B : ℝ), 0 < b → 0 < ε → ∃ C h₁ : ℝ, ∀ᶠ L : ℕ in atTop, ∀ l : ℕ, l ≤ L →
    ∀ N : ℕ, 2 * L ^ A ≤ N → ∀ h : ℝ, h₁ ≤ h → h ≤ B * Real.log L →
      ∑ k ∈ Finset.range (L ^ A), ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N h k} ≤
        ENNReal.ofReal (C * (L : ℝ) ^ ε * Real.exp (b * h))

/-- **Typical prices.**  The price of a way of `n` units of time to the place `y` is close to
`n * (speed K p + gap (speed K) K p (y / n))`. -/
def TypicalPrices (K p : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
    blockLaw.real {ω | δ * (n + |(y : ℝ)|) ≤ |price (K - p) p Set.univ ω 0 n 0 y -
      n * (speed K p + gap (speed K) K p (y / n))|} ≤ C * Real.exp (-(c * (n + |(y : ℝ)|)))

/-- **Short ways.**  In the first `R` units of time a best way doesn't go farther than `B * R`. -/
def ShortWays (K p : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ A : ℕ, ∃ C : ℝ, ∀ R N : ℕ, 1 ≤ R → R ≤ N → ∀ x : ℤ,
    blockLaw.real {ω | ∃ y : ℤ, B * R ≤ |(y : ℝ) - x| ∧
      price (K - p) p Set.univ ω 0 R x y + flat K p ω R (N - R) y = flat K p ω 0 N x} ≤
        C / (R : ℝ) ^ A

end KExclusionFlux.KExclusion.Price
