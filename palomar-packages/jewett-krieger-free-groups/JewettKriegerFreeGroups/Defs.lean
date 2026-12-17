/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions

The shared block repeats the definitions of the file `Challenge` byte for byte. All proof files
import this file.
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

end JewettKriegerFreeGroups
