/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Metrizable.Basic

/-!
# Naive entropy and finite stabilizers

L. Bowen, *Examples in the entropy theory of countable group actions*, arXiv:1704.06349v3,
page 59, Question 9:

> If `Γ ↷^T (X, µ)` is ergodic and has positive naive entropy (topological or measure) then is
> `Stab_T(x)` finite for a.e. `x`?

This is the text of version 3 (December 2018). Versions 1 and 2 (April 2017) have another
Question 9: they ask it for Rokhlin entropy, and add that the same question makes sense with naive
entropy. Version 3 gives a counterexample for Rokhlin entropy and keeps naive entropy.

The question has two versions. `question_9` says that the answer is yes for *measure* naive
entropy, for every countable group, and no for *topological* naive entropy. The second answer
rests on a trivial example; see the remark below.

## How the words of the question are read

* **Conventions of the article** (Section 2.1): `Γ` is a countable group, all measure spaces are
  standard, `µ` is a probability measure and the action preserves it.
* **Action**: a group action in the usual sense, so `(gh)x = g(hx)` for all `x`, as in Section 1.2
  of the article, and each `x ↦ gx` is measurable. (Section 2.1 allows exceptions on sets of measure
  zero. For a countable group these can be removed. Choose each `T^g` as a Borel map that is defined
  everywhere. The points `x` with `T^1 x = x` and `T^(gh) (T^k x) = T^g (T^h (T^k x))` for all
  `g, h, k` form a set of full measure that every `T^g` maps into itself, and on it `T` is an action.)
* **Ergodic**: Mathlib's `ErgodicSMul`. The action preserves `µ`, and every measurable set that is
  invariant up to measure zero has measure `0` or its complement has measure `0`.
* **Partition**: a countable measurable partition, given as a sequence of disjoint measurable sets
  that cover `X`. Sets in the sequence may be empty, so finite partitions are included.
* **Entropy of a partition**: the Shannon entropy `-∑ µ(P) log µ(P)`, with natural logarithms and
  values in `[0, ∞]`. Empty sets contribute `0`.
* **Measure naive entropy** (Definition 7): for a partition `P` the infimum of `H(P^W) / |W|` over
  all finite nonempty `W ⊆ Γ`, where `P^W` is the common refinement of the partitions `w⁻¹P` with
  `w ∈ W`. For the action the supremum over all partitions `P` of finite entropy. That `W` is
  nonempty is said on page 9 of the article (`F ⋐ Γ` means a nonempty finite subset); page 18 leaves
  the word out. The first reading is taken, since `W = ∅` would give `0 / 0`.
* **Topological naive entropy** (Definition 8): for an open cover `U` the infimum of
  `log N(U^W) / |W|`, where `N` is the smallest number of members of a subcover. For the action the
  supremum over all finite open covers. Here `X` is a compact metrizable space, the action is by
  homeomorphisms, and `µ` is a Borel measure.

## Remark

The negative answer in the topological version rests on an easy example, in which `µ` is the measure
of a single fixed point. It shows only that the topological naive entropy of `X` says nothing about
the points that `µ` sees. The answer stays no if `µ` has to be positive on every nonempty open set.
An example is in Section 6 of the page `positive-naive-entropy-forces-finite-stabilizers-proof` of the
repository. It is not formalised here.
-/

@[expose] public section

-- BEGIN SHARED BLOCK

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace NaiveEntropy

/-- The common refinement `P^W` of the families `w⁻¹P`, `w ∈ W`. Its members are given by a choice
of a member `P (i w)` for each `w ∈ W`; this one consists of all `x` with `w • x ∈ P (i w)` for all
`w ∈ W`. -/
def refinement {Γ X ι : Type} [SMul Γ X] (P : ι → Set X) (W : Finset Γ) : (W → ι) → Set X :=
  fun i => {x | ∀ w : W, (w : Γ) • x ∈ P (i w)}

/-- The sets `P i` are measurable and disjoint, and they cover `X`. -/
def IsMeasurablePartition {X ι : Type} [MeasurableSpace X] (P : ι → Set X) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ

/-- The Shannon entropy `-∑ µ(P i) log µ(P i)`, with values in `[0, ∞]`. -/
noncomputable def shannonEntropy {X ι : Type} [MeasurableSpace X] (μ : Measure X)
    (P : ι → Set X) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (-(μ.real (P i) * Real.log (μ.real (P i))))

/-- The naive entropy of the partition `P`: the infimum of `H(P^W) / |W|` over all finite nonempty
`W ⊆ Γ`. -/
noncomputable def naiveEntropyOf (Γ : Type) {X ι : Type} [SMul Γ X] [MeasurableSpace X]
    (μ : Measure X) (P : ι → Set X) : ℝ≥0∞ :=
  ⨅ (W : Finset Γ) (_ : W.Nonempty), shannonEntropy μ (refinement P W) / (W.card : ℝ≥0∞)

/-- The measure naive entropy of the action of `Γ` on `(X, μ)`: the supremum over all countable
measurable partitions of finite entropy. -/
noncomputable def naiveEntropy (Γ : Type) {X : Type} [SMul Γ X] [MeasurableSpace X]
    (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (P : ℕ → Set X) (_ : IsMeasurablePartition P) (_ : shannonEntropy μ P ≠ ∞), naiveEntropyOf Γ μ P

/-- The smallest number of members of the family `U` that cover `X`. -/
noncomputable def coverNumber {X ι : Type} (U : ι → Set X) : ℕ :=
  sInf {n | ∃ s : Finset ι, (⋃ i ∈ s, U i) = Set.univ ∧ s.card = n}

/-- The topological naive entropy of the cover `U`: the infimum of `log N(U^W) / |W|` over all
finite nonempty `W ⊆ Γ`. -/
noncomputable def topologicalNaiveEntropyOf (Γ : Type) {X ι : Type} [SMul Γ X]
    (U : ι → Set X) : ℝ≥0∞ :=
  ⨅ (W : Finset Γ) (_ : W.Nonempty),
    ENNReal.ofReal (Real.log (coverNumber (refinement U W) : ℝ)) / (W.card : ℝ≥0∞)

/-- The topological naive entropy of the action of `Γ` on `X`: the supremum over all finite open
covers. -/
noncomputable def topologicalNaiveEntropy (Γ X : Type) [SMul Γ X] [TopologicalSpace X] : ℝ≥0∞ :=
  ⨆ (n : ℕ) (U : Fin n → Set X) (_ : ∀ i, IsOpen (U i)) (_ : (⋃ i, U i) = Set.univ),
    topologicalNaiveEntropyOf Γ U

/-- The measure version of the question: if the action is ergodic and has positive measure naive
entropy, then almost every point has a finite stabilizer. -/
def MeasureVersion : Prop :=
  ∀ (Γ X : Type) [Group Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction Γ X] [MeasurableConstSMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
    [ErgodicSMul Γ X μ],
    0 < naiveEntropy Γ μ → ∀ᵐ x ∂μ, (MulAction.stabilizer Γ x : Set Γ).Finite

/-- The topological version of the question: the same for a continuous action on a compact
metrizable space with an ergodic measure, and with positive topological naive entropy. -/
def TopologicalVersion : Prop :=
  ∀ (Γ X : Type) [Group Γ] [Countable Γ] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
    [ErgodicSMul Γ X μ],
    0 < topologicalNaiveEntropy Γ X → ∀ᵐ x ∂μ, (MulAction.stabilizer Γ x : Set Γ).Finite

-- END SHARED BLOCK

/-- **Bowen, Question 9.** The answer is yes for measure naive entropy, and no for topological naive
entropy. -/
theorem question_9 : MeasureVersion ∧ ¬ TopologicalVersion := by
  sorry

end NaiveEntropy
