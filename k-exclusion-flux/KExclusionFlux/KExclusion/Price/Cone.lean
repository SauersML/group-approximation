/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A cone of directions with the same price: what is assumed

This file contains definitions only.  Nothing is proved here.

The *direction* of a way is the number of its steps to the right minus the number of those to the
left, divided by its time.  For large times the price in the direction `v` is about `w + g v` for
each unit of time, where `g` is convex and never negative.  Suppose that `g` vanishes exactly on an
interval `[lo, hi]` with `lo < hi`: a *cone* of directions in which every way has the same price.
The *excess* of a way is its price minus `w` times its time.

`Cone a b w lo hi g` collects what is used about such prices:

* the mean price is never below its limit (`mean_ge`), and at the two ends of the cone the mean
  price for each unit of time tends to `w` (`tendsto_lo`, `tendsto_hi`);
* prices are close to their means (`tail`);
* inside the cone the mean square of the excess is at most about the time to the power `31 / 30`
  (`size_le`), and it is at least the time to every power below one, for some time that is not
  larger (`size_ge`).  So the excess is about the square root of the time.

This is impossible (`NoCone`, proved in `Price/Around` as `noCone`).  For K-exclusion it follows
that the flux has no corner: at a corner of the flux there is such a cone, with `a = K - p` and
`b = p` for the density `p`, and `w` is the flux at `p`.

The idea, a long way along an end of the cone that has to keep to its row, is due to OpenAI
(24 September 2026) and to S. Armstrong and A. Bou-Rabee (28 November 2026), for first passage
percolation.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-- The excess of the best way from the place `x` at the time `m` to the place `y` at the time
`m + n`: its price minus `w` for each unit of time. -/
noncomputable def excess (a b w : ℝ) (ω : Blocks) (m n : ℕ) (x y : ℤ) : ℝ :=
  price a b Set.univ ω m n x y - w * n

/-- The directions in the middle half of the interval `[lo, hi]`. -/
def Inner (lo hi v : ℝ) : Prop :=
  |v - (lo + hi) / 2| ≤ (hi - lo) / 4

/-- **A cone of directions with the same price.** -/
structure Cone (a b w lo hi : ℝ) (g : ℝ → ℝ) : Prop where
  /-- A step to the right has a positive price. -/
  a_pos : 0 < a
  /-- A step to the left has a positive price. -/
  b_pos : 0 < b
  /-- The cone is not a single direction. -/
  lo_lt_hi : lo < hi
  neg_one_lt : -1 < lo
  lt_one : hi < 1
  convex : ConvexOn ℝ Set.univ g
  nonneg : ∀ v, 0 ≤ g v
  /-- The cone is exactly the set where `g` vanishes. -/
  eq_zero_iff : ∀ v, g v = 0 ↔ v ∈ Set.Icc lo hi
  /-- In directions beyond `-1` and `1` the steps alone cost the whole price. -/
  far : ∀ v, 1 ≤ |v| → w + g v ≤ max (a * v) (-(b * v))
  /-- The mean price is never below its limit. -/
  mean_ge : ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
    n * g (y / n) ≤ ∫ ω, excess a b w ω 0 n 0 y ∂blockLaw
  /-- At the left end of the cone the mean excess for each unit of time tends to zero. -/
  tendsto_lo : Tendsto (fun n : ℕ ↦ (∫ ω, excess a b w ω 0 n 0 ⌊lo * n⌋ ∂blockLaw) / n) atTop (𝓝 0)
  /-- At the right end of the cone the mean excess for each unit of time tends to zero. -/
  tendsto_hi : Tendsto (fun n : ℕ ↦ (∫ ω, excess a b w ω 0 n 0 ⌊hi * n⌋ ∂blockLaw) / n) atTop (𝓝 0)
  /-- Prices are close to their means. -/
  tail : ∃ c C : ℝ, 0 < c ∧ ∀ (n : ℕ) (y : ℤ) (s : ℝ), 1 ≤ n → 0 ≤ s → s ≤ n →
    blockLaw.real {ω | s ≤ |excess a b w ω 0 n 0 y - ∫ ω', excess a b w ω' 0 n 0 y ∂blockLaw|} ≤
      C * Real.exp (-(c * s ^ 2 / n))
  /-- Inside the cone the excess is hardly larger than the square root of the time. -/
  size_le : ∃ C : ℝ, ∀ (n : ℕ) (y : ℤ), 1 ≤ n → Inner lo hi (y / n) →
    ∫ ω, excess a b w ω 0 n 0 y ^ 2 ∂blockLaw ≤ C * (n : ℝ) ^ (31 / 30 : ℝ)
  /-- Inside the cone the excess is, for some time up to `n`, hardly smaller than the square root of
  `n`. -/
  size_ge : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (y : ℤ), 1 ≤ m ∧ m ≤ n ∧
    Inner lo hi (y / m) ∧ (n : ℝ) ^ (1 - ε) ≤ ∫ ω, excess a b w ω 0 m 0 y ^ 2 ∂blockLaw

/-- **There is no such cone.**  This is proved in `Price/Around` (`noCone`). -/
def NoCone : Prop :=
  ∀ (a b w lo hi : ℝ) (g : ℝ → ℝ), ¬ Cone a b w lo hi g

end KExclusionFlux.KExclusion.Price
