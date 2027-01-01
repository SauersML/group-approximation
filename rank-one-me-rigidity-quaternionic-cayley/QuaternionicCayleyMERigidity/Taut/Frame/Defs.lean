/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Algebra.WordMetric
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Couplings of groups, integrable couplings, and couplings given by isometries: definitions

A *coupling* of two countable groups `A` and `B` is a measure space `(Ω, m)` with an action of
`A × B` that preserves `m`, such that each of the two groups has a fundamental domain of finite
measure (M. Gromov). We write `X` for a fundamental domain of `B` and `Y` for one of `A`; so `X`
stands for the quotient `B \ Ω`, on which `A` acts, and `Y` for `A \ Ω`, on which `B` acts.

For `a : A` and almost every `ω ∈ X` there is exactly one `b : B` with `(a, b) • ω ∈ X`. This is the
cocycle `A × X → B` of the fundamental domain `X`. The coupling is *integrable* if
the word length of this `b` is an integrable function on `X` for every `a`, for a suitable `X`, and
the same with `A` and `B` exchanged (U. Bader, A. Furman and R. Sauer, arXiv:1006.5193; there it is
called integrable, or `L¹`-integrable).

These are the only definitions that the statement of the rigidity theorem needs besides the
hyperbolic space and its lattices.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut

universe u

section Couplings

variable (A B : Type*) [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]

/-- `Y` is a fundamental domain of finite measure for the first group: almost every `ω` is moved into
`Y` by exactly one element of `A`. -/
structure IsLeftDomain (m : Measure Ω) (Y : Set Ω) : Prop where
  measurableSet : MeasurableSet Y
  measure_ne_top : m Y ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! a : A, (a, (1 : B)) • ω ∈ Y

/-- `X` is a fundamental domain of finite measure for the second group: almost every `ω` is moved
into `X` by exactly one element of `B`. -/
structure IsRightDomain (m : Measure Ω) (X : Set Ω) : Prop where
  measurableSet : MeasurableSet X
  measure_ne_top : m X ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! b : B, ((1 : A), b) • ω ∈ X

/-- `(Ω, m)` is a *coupling* of the groups `A` and `B`. -/
structure IsCoupling (m : Measure Ω) : Prop where
  measurable_smul : ∀ g : A × B, Measurable fun ω : Ω => g • ω
  invariant : ∀ g : A × B, m.map (fun ω => g • ω) = m
  ne_zero : m ≠ 0
  left : ∃ Y : Set Ω, IsLeftDomain A B m Y
  right : ∃ X : Set Ω, IsRightDomain A B m X

/-- The coupling is *ergodic*: an invariant measurable set is null or has a null complement. -/
def IsErgodic (m : Measure Ω) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → (∀ g : A × B, (fun ω => g • ω) ⁻¹' E = E) → m E = 0 ∨ m Eᶜ = 0

/-- The cocycle from the first group to the second one is integrable for a suitable fundamental
domain `X`: for every `a`, the word length of the `b` with `(a, b) • ω ∈ X` is integrable over `X`.
The word length belongs to a finite symmetric generating set `S` of `B`; another set gives the same
condition. For almost every `ω ∈ X` there is only one such `b`, so the infimum is its length. -/
def IsRightIntegrable (m : Measure Ω) : Prop :=
  ∃ (S : Finset B) (X : Set Ω), WordMetric.IsSymmetricGeneratingSet (S : Set B) ∧
    IsRightDomain A B m X ∧
    ∀ a : A, ∫⁻ ω in X, ⨅ (b : B) (_ : (a, b) • ω ∈ X),
      (WordMetric.wordNorm (S : Set B) b : ℝ≥0∞) ∂m ≠ ∞

/-- The cocycle from the second group to the first one is integrable for a suitable fundamental
domain `Y`. -/
def IsLeftIntegrable (m : Measure Ω) : Prop :=
  ∃ (S : Finset A) (Y : Set Ω), WordMetric.IsSymmetricGeneratingSet (S : Set A) ∧
    IsLeftDomain A B m Y ∧
    ∀ b : B, ∫⁻ ω in Y, ⨅ (a : A) (_ : (a, b) • ω ∈ Y),
      (WordMetric.wordNorm (S : Set A) a : ℝ≥0∞) ∂m ≠ ∞

/-- The coupling is *integrable*: both cocycles are integrable, each for a suitable fundamental
domain. -/
def IsIntegrable (m : Measure Ω) : Prop :=
  IsRightIntegrable A B m ∧ IsLeftIntegrable A B m

/-- `A` and `B` act on the metric space `H`. The coupling is *given by isometries of `H`* if there is
a measurable family `Θ ω` of isometries of `H` onto itself with `Θ ((a, b) ω) = b ∘ Θ ω ∘ a⁻¹` for
almost every `ω`. Measurable means that `Θ ω y` is a measurable function of `ω` for each `y`. -/
def IsGivenByIsometries (H : Type*) [PseudoEMetricSpace H] [MeasurableSpace H] [MulAction A H]
    [MulAction B H] (m : Measure Ω) : Prop :=
  ∃ Θ : Ω → (H ≃ᵢ H), (∀ y : H, Measurable fun ω => Θ ω y) ∧
    ∀ (a : A) (b : B), ∀ᵐ ω ∂m, ∀ y : H, Θ ((a, b) • ω) (a • y) = b • Θ ω y

end Couplings

/-- The groups `A` and `B` are *measure equivalent*: they have a coupling. The notion is meant for
countable groups; the definition does not ask for it, the theorems do. -/
def MeasureEquivalent (A B : Type u) [Group A] [Group B] : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MulAction (A × B) Ω)
    (m : Measure Ω), IsCoupling A B m

end QuaternionicCayleyMERigidity.Lib.Taut
