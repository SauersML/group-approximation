/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The rings of finitely many clocks in a short time: the statements

Finitely many clocks `i : I` ring in an interval of time, clock `i` on average `ρ i` times.  The list
`w` of the labels of all rings, in the order of time, has probability

`ringWeight ρ w = exp (-∑ ρ) * (product of ρ over w) / (length of w)!`.

* `Splitting`: the rings of two disjoint sets of clocks are independent.
* `LongRuns`: let every clock act on a set of sites of `ℤ` of diameter less than `m`.  If each site is
  hit on average at most `16 ^ (-m)` times, then `n` given neighbouring sites are all hit with
  probability at most `16 ^ (-n)`.

The tails of the block around a window follow from the last statement, see `SmallTail.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Quiet

universe u

section Words

variable {I : Type u} [Fintype I]

/-- The probability that exactly the clocks `w` ring, in this order, if clock `i` rings on average
`ρ i` times. -/
noncomputable def ringWeight (ρ : I → ℝ≥0) (w : List I) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-∑ i, (ρ i : ℝ))) * ((w.map ρ).prod / (w.length.factorial : ℝ≥0))

/-- The mean of a function of the rings. -/
noncomputable def ringMean (ρ : I → ℝ≥0) (F : List I → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w : List I, (ringWeight ρ w : ℝ≥0∞) * F w

open Classical in
/-- The probability of a property of the rings. -/
noncomputable def ringProb (ρ : I → ℝ≥0) (E : List I → Prop) : ℝ≥0∞ :=
  ringMean ρ fun w ↦ if E w then 1 else 0

omit [Fintype I] in
/-- Only the clocks with the property `p` ring. -/
def onlyRate (p : I → Prop) [DecidablePred p] (ρ : I → ℝ≥0) : I → ℝ≥0 :=
  fun i ↦ if p i then ρ i else 0

end Words

/-- The rings of the clocks with the property `p` and those of the others are independent, each with
its original law. -/
def Splitting : Prop :=
  ∀ {I : Type u} [Fintype I] (ρ : I → ℝ≥0) (p : I → Prop) [DecidablePred p]
    (Φ : List I → List I → ℝ≥0∞),
    ringMean ρ (fun w ↦ Φ (w.filter fun i ↦ p i) (w.filter fun i ↦ ¬ p i)) =
      ringMean (onlyRate p ρ) fun u ↦ ringMean (onlyRate (fun i ↦ ¬ p i) ρ) fun v ↦ Φ u v

/-- Clock `i` acts on the sites `z` with `T i z`.  Any two of these differ by less than `m`, and each
site is hit on average at most `16 ^ (-m)` times.  Then the `n` sites `z, z + 1, ..., z + n - 1` are all
hit with probability at most `16 ^ (-n)`. -/
def LongRuns : Prop :=
  ∀ {I : Type u} [Fintype I] (ρ : I → ℝ≥0) (T : I → ℤ → Prop) (m : ℕ), 0 < m →
    (∀ i z z', T i z → T i z' → z' < z + m) →
    (∀ z, ∑ i, (open Classical in onlyRate (fun i ↦ T i z) ρ i) ≤ (1 / 16) ^ m) →
    ∀ (z : ℤ) (n : ℕ),
      ringProb ρ (fun w ↦ ∀ s : ℕ, s < n → ∃ i ∈ w, T i (z + s)) ≤ (((1 / 16) ^ n : ℝ≥0) : ℝ≥0∞)

end FiniteRangeExclusion.Growth.Quiet
