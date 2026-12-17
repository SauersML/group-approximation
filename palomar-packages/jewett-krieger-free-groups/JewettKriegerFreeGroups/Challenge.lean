/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Uniquely ergodic models of actions of free groups

The question is Question 5.4 (Seward) in J. Buzzi, N. Chandgotia, M. Foreman, S. Gao,
F. García-Ramos, A. Gorodetski, F. Le Maître, F. Rodríguez-Hertz and M. Sabok, *Open questions in
descriptive set theory and dynamical systems*, arXiv:2305.00248v1 (29 April 2023), Section 5.2,
page 12:

> Do we have uniquely ergodic topological models for every measure-preserving group action of a free
> group?

The text before it says: "A finer construction (the Jewett-Krieger theorem) allows you to realize
measure-preserving transformations with uniquely ergodic topological dynamical systems." So the
question asks whether the theorem of R. Jewett (1970) and W. Krieger (1972), which is about the
group `ℤ`, holds for free groups.

The answer is no for every free group on at least two generators. The question does not say whether
the actions are to be free, and both cases are answered: every countable free group on at least two
generators has an essentially free action without such a model
(`exists_free_ergodic_action_without_model`), and a much shorter proof gives an action on the
circle that is not essentially free (`exists_circle_action_without_model`).

The reason is a condition that holds for all actions of all groups that have a uniquely ergodic
model (`reappears_of_hasUniquelyErgodicCompactModel`).

## How the words of the question are read

* **Measure-preserving action.** A group `G` acts on a set `X` with a probability measure `μ`. Every
  `g` acts by a measurable map (`MeasurableConstSMul`) that preserves `μ`
  (`SMulInvariantMeasure`). In both examples `X` is a standard Borel space.
* **Ergodic** (`ErgodicSMul`, from Mathlib): the measure is invariant, and a measurable set `s` with
  `g⁻¹ s = s` up to a null set, for every `g`, is null or has a null complement. An action with a
  uniquely ergodic model is ergodic, so the question is about ergodic actions, and both examples are
  ergodic.
* **Uniquely ergodic topological model** (`HasUniquelyErgodicModel`): a continuous action on a
  compact metrizable space with exactly one invariant Borel probability measure, isomorphic to the
  given action modulo null sets. For compact Hausdorff spaces that are not metrizable, the measures
  are regular Borel measures (`HasUniquelyErgodicCompactModel`). The examples have no model of
  either kind.
* **Isomorphic modulo null sets** (`Isomorphic`): by measurable point maps in both directions. For
  compact spaces that are not metrizable this is narrower than an isomorphism of measure algebras.

## Limits

* The essentially free action is for free groups with a countable set of generators. The example on
  the circle is for every free group on at least two generators; it is not essentially free.
* The universe `v` of the space `Y` is arbitrary.
* No human expert has reviewed this work.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `JewettKriegerFreeGroups/Challenge.lean` and `JewettKriegerFreeGroups/Defs.lean`)

set_option autoImplicit false

open MeasureTheory Filter Topology TopologicalSpace
open scoped Pointwise symmDiff

namespace JewettKriegerFreeGroups

universe u v w

/-- The action is **essentially free**: for every `g ≠ 1` almost no point is fixed by `g`. -/
def EssentiallyFree (G : Type u) [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ᵐ x ∂μ, g • x ≠ x

/-- Two actions are **isomorphic modulo null sets**: there are measure-preserving maps `φ` and `ψ`
in both directions which are inverse to each other almost everywhere, and `φ` commutes with every
element of the group almost everywhere. -/
def Isomorphic (G : Type u) [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
    {Y : Type v} [MeasurableSpace Y] [MulAction G Y] (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ (φ : X → Y) (ψ : Y → X), MeasurePreserving φ μ ν ∧ MeasurePreserving ψ ν μ ∧
    (∀ᵐ x ∂μ, ψ (φ x) = x) ∧ (∀ᵐ y ∂ν, φ (ψ y) = y) ∧ ∀ g : G, ∀ᵐ x ∂μ, φ (g • x) = g • φ x

/-- `ν` is an invariant probability measure, and it is **the only one**. On a topological space
with its Borel sets this is unique ergodicity. -/
def IsTheOnlyInvariantMeasure (G : Type u) [Group G] {Y : Type v} [MeasurableSpace Y]
    [MulAction G Y] (ν : Measure Y) : Prop :=
  IsProbabilityMeasure ν ∧ SMulInvariantMeasure G Y ν ∧
    ∀ ν' : Measure Y, IsProbabilityMeasure ν' → SMulInvariantMeasure G Y ν' → ν' = ν

/-- The action of `G` on `(X, μ)` **has a uniquely ergodic topological model**: there is a
continuous action of `G` on a compact metrizable space `Y` with exactly one invariant Borel
probability measure `ν`, such that `(X, μ)` and `(Y, ν)` are isomorphic modulo null sets. -/
def HasUniquelyErgodicModel (G : Type u) [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y)
    (ν : Measure Y), IsTheOnlyInvariantMeasure G ν ∧ Isomorphic G μ ν

/-- A weaker property: the space `Y` is compact and Hausdorff, not necessarily metrizable, and `ν`
is the only invariant probability measure among the *regular* Borel measures. On a compact
metrizable space every Borel probability measure is regular. -/
def HasUniquelyErgodicCompactModel (G : Type u) [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y)
    (ν : Measure Y), ν.Regular ∧ IsProbabilityMeasure ν ∧ SMulInvariantMeasure G Y ν ∧
      (∀ ν' : Measure Y, ν'.Regular → IsProbabilityMeasure ν' → SMulInvariantMeasure G Y ν' →
        ν' = ν) ∧ Isomorphic G μ ν

/-- Measurable sets `A 0, A 1, ...` of positive measure are **asymptotically invariant** if
`μ (g A_n ∆ A_n) / μ (A_n)` tends to `0` for every `g`. The measures `μ (A_n)` may tend to `0`. -/
def AsymptoticallyInvariant (G : Type u) [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) (A : ℕ → Set X) : Prop :=
  (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) ≠ 0) ∧
    ∀ g : G, Tendsto (fun n => μ.real ((g • A n) ∆ A n) / μ.real (A n)) atTop (𝓝 0)

/-- The action **reappears in its almost invariant parts**: it is weakly contained in the sequence
of its restrictions to `A_n`, for all asymptotically invariant `A_n`. In detail: for every
measurable colouring `α` of `X` with finitely many colours, every finite `F ⊆ G` and every `ε > 0`
there is for all large `n` a measurable colouring `γ` such that every pattern `w` on `F` has in
`A_n`, for `γ`, up to `ε` the same frequency as in the whole space for `α`. -/
def ReappearsInAlmostInvariantParts (G : Type u) [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop :=
  ∀ A : ℕ → Set X, AsymptoticallyInvariant G μ A →
    ∀ (k : ℕ) (α : X → Fin k), Measurable α → ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∃ γ : X → Fin k, Measurable γ ∧ ∀ w : G → Fin k,
        |μ.real {x | x ∈ A n ∧ ∀ g ∈ F, γ (g⁻¹ • x) = w g} / μ.real (A n)
          - μ.real {x | ∀ g ∈ F, α (g⁻¹ • x) = w g}| < ε

-- END SHARED BLOCK

/-- **The Jewett-Krieger theorem fails for free groups, also for free actions.** Every countable
free group on at least two generators has an ergodic and essentially free measure-preserving action
on a standard probability space that has no uniquely ergodic topological model, not even on a
compact Hausdorff space that is not metrizable. -/
theorem exists_free_ergodic_action_without_model (S : Type u) [Countable S] [Nontrivial S] :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (_ : MulAction (FreeGroup S) X) (_ : MeasurableConstSMul (FreeGroup S) X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      ErgodicSMul (FreeGroup S) X μ ∧ EssentiallyFree (FreeGroup S) μ ∧
      ¬HasUniquelyErgodicModel.{u, v, 0} (FreeGroup S) μ ∧
      ¬HasUniquelyErgodicCompactModel.{u, v, 0} (FreeGroup S) μ := by
  sorry

/-- **The short answer to the question as printed: no, for every free group on at least two
generators.** Such a group has an ergodic action on the circle `ℝ/ℤ` with its Haar probability
measure that has no uniquely ergodic topological model. One generator acts by the rotation by `√2`,
a second one moves each point by `0` or by `1/2`, and all others act trivially. This action is not
essentially free, because the square of the second one acts trivially. -/
theorem exists_circle_action_without_model (S : Type u) [Nontrivial S] :
    ∃ (a b : S) (_ : MulAction (FreeGroup S) UnitAddCircle)
      (_ : MeasurableConstSMul (FreeGroup S) UnitAddCircle), a ≠ b ∧
      (∀ x : UnitAddCircle, FreeGroup.of a • x = x ∨
        FreeGroup.of a • x = x + ((1 / 2 : ℝ) : UnitAddCircle)) ∧
      (∀ x : UnitAddCircle, FreeGroup.of b • x = x + ((√2 : ℝ) : UnitAddCircle)) ∧
      (∀ s, s ≠ a → s ≠ b → ∀ x : UnitAddCircle, FreeGroup.of s • x = x) ∧
      ErgodicSMul (FreeGroup S) UnitAddCircle (volume : Measure UnitAddCircle) ∧
      ¬HasUniquelyErgodicModel.{u, v, 0} (FreeGroup S) (volume : Measure UnitAddCircle) ∧
      ¬HasUniquelyErgodicCompactModel.{u, v, 0} (FreeGroup S)
        (volume : Measure UnitAddCircle) := by
  sorry

/-- **The reason, for all groups.** If a measure-preserving action of a group on a probability space
has a uniquely ergodic model, on a compact metrizable or only compact Hausdorff space, then it
reappears in its almost invariant parts. -/
theorem reappears_of_hasUniquelyErgodicCompactModel {G : Type u} [Group G] {X : Type w}
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (h : HasUniquelyErgodicCompactModel.{u, v, w} G μ) :
    ReappearsInAlmostInvariantParts G μ := by
  sorry

end JewettKriegerFreeGroups
