import Mathlib

/-!
# Uniquely ergodic models of actions of free groups: the statement

**The printed question.** J. Buzzi, N. Chandgotia, M. Foreman, S. Gao, F. García-Ramos,
A. Gorodetski, F. Le Maître, F. Rodríguez-Hertz, M. Sabok, *Open questions in descriptive set
theory and dynamical systems*, https://arxiv.org/abs/2305.00248, section "Uniquely ergodic
actions", verbatim:

> [Seward] Do we have uniquely ergodic topological models for every measure-preserving group
> action of a free group?

The text before it: "A finer construction (the Jewett-Krieger theorem) allows you to realize
measure-preserving transformations with uniquely ergodic topological dynamical systems."

**How the question is read.** The group is a free group, and the action need not be free. A
uniquely ergodic system is ergodic, so an action that is not ergodic has no uniquely ergodic
model (`HasUniquelyErgodicModel.ergodic` in the file `Necessary`), and the question is about
ergodic actions. For the group `ℤ`, the free group on one generator, the answer is yes (R. Jewett,
1970; W. Krieger, 1972). It is yes for all free ergodic actions of amenable groups (A. Rosenthal,
unpublished; B. Weiss, https://arxiv.org/abs/2501.04445).

**The answer.** No for the free group on two generators, even for actions that are ergodic and
essentially free on a standard probability space: `ExistsFreeErgodicActionWithoutModel`. The
reason is a condition that every action of every group with a uniquely ergodic model satisfies:
`ReappearsInAlmostInvariantParts`.

We found no earlier answer. No human expert has reviewed this.

This file contains the definitions and the statements only.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped Pointwise symmDiff

namespace JewettKrieger

universe u v w

/-! ### Actions, isomorphism, unique ergodicity

A measure-preserving action of `G` on a probability space `(X, μ)` is given by Mathlib's classes
`MulAction G X`, `MeasurableConstSMul G X` (every `g` acts by a measurable map),
`IsProbabilityMeasure μ` and `SMulInvariantMeasure G X μ` (every `g` preserves `μ`). It is ergodic
if `ErgodicSMul G X μ`: the measure is invariant, and every measurable set `s` with `g⁻¹ s = s` up
to a null set, for every `g`, is null or conull. -/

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
metrizable space every Borel probability measure is regular.

`Isomorphic` means by measurable point maps in both directions; for spaces that are not metrizable
this is narrower than an isomorphism of measure algebras. -/
def HasUniquelyErgodicCompactModel (G : Type u) [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y)
    (ν : Measure Y), ν.Regular ∧ IsProbabilityMeasure ν ∧ SMulInvariantMeasure G Y ν ∧
      (∀ ν' : Measure Y, ν'.Regular → IsProbabilityMeasure ν' → SMulInvariantMeasure G Y ν' →
        ν' = ν) ∧ Isomorphic G μ ν

/-! ### The answer for the free group on two generators -/

/-- The property the question asks about, for one group `G`: every ergodic measure-preserving
action of `G` on a standard probability space has a uniquely ergodic topological model. -/
def EveryErgodicActionHasModel (G : Type u) [Group G] : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [IsProbabilityMeasure μ],
    ErgodicSMul G X μ → HasUniquelyErgodicModel.{u, v, 0} G μ

/-- **The counterexample.** There is an ergodic and essentially free measure-preserving action of
`G` on a standard probability space that has no uniquely ergodic topological model, not even on a
compact Hausdorff space that is not metrizable; there too the isomorphisms are measurable point
maps in both directions, see `HasUniquelyErgodicCompactModel`.

The theorem `freeGroup_exists_action_without_model` in `Main.lean` is this statement for
`G = FreeGroup (Fin 2)`. -/
def ExistsFreeErgodicActionWithoutModel (G : Type u) [Group G] : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (_ : MulAction G X)
    (_ : MeasurableConstSMul G X) (μ : Measure X) (_ : IsProbabilityMeasure μ),
    ErgodicSMul G X μ ∧ EssentiallyFree G μ ∧
      ¬ HasUniquelyErgodicModel.{u, v, 0} G μ ∧ ¬ HasUniquelyErgodicCompactModel.{u, v, 0} G μ

/-! ### The necessary condition, for all groups -/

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
`A_n`, for `γ`, up to `ε` the same frequency as in the whole space for `α`.

The theorem `HasUniquelyErgodicCompactModel.reappears` in `Necessary.lean` states this for every
measure-preserving action that has a uniquely ergodic model, also on a compact Hausdorff space. -/
def ReappearsInAlmostInvariantParts (G : Type u) [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] (μ : Measure X) : Prop :=
  ∀ A : ℕ → Set X, AsymptoticallyInvariant G μ A →
    ∀ (k : ℕ) (α : X → Fin k), Measurable α → ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∃ γ : X → Fin k, Measurable γ ∧ ∀ w : G → Fin k,
        |μ.real {x | x ∈ A n ∧ ∀ g ∈ F, γ (g⁻¹ • x) = w g} / μ.real (A n)
          - μ.real {x | ∀ g ∈ F, α (g⁻¹ • x) = w g}| < ε

/-! ### Two checks of the definitions -/

/-- An action has a uniquely ergodic model if it is itself uniquely ergodic. -/
theorem hasUniquelyErgodicModel_self (G : Type u) [Group G] {Y : Type v} [TopologicalSpace Y]
    [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] (ν : Measure Y) (h : IsTheOnlyInvariantMeasure G ν) :
    HasUniquelyErgodicModel.{u, v, v} G ν :=
  ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ν, h, id, id, MeasurePreserving.id ν, MeasurePreserving.id ν,
    ae_of_all _ fun _ => rfl, ae_of_all _ fun _ => rfl, fun _ => ae_of_all _ fun _ => rfl⟩

/-- A model on a compact metrizable space is a model on a compact Hausdorff space. -/
theorem HasUniquelyErgodicModel.compact {G : Type u} [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] {μ : Measure X} (h : HasUniquelyErgodicModel.{u, v, w} G μ) :
    HasUniquelyErgodicCompactModel.{u, v, w} G μ := by
  obtain ⟨Y, _, _, _, _, _, _, _, ν, ⟨hp, hi, hu⟩, hiso⟩ := h
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ν, inferInstance, hp, hi, fun ν' _ h1 h2 => hu ν' h1 h2, hiso⟩

end JewettKrieger
