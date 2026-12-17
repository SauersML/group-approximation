/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure

/-!
# The definitions of the statement

The shared block repeats the definitions of `Challenge.lean`, so that all files of the proof can use them.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Solution.lean`)

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace TreeableNotStronglyTreeable

section Definitions

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X]

/-- The maps `a g : X → X` are an action of the group `Γ`, and each of them preserves `μ`. -/
structure IsAction (a : Γ → X → X) (μ : Measure X) : Prop where
  one : ∀ x, a 1 x = x
  mul : ∀ g h x, a (g * h) x = a g (a h x)
  measurePreserving : ∀ g, MeasurePreserving (a g) μ μ

/-- The action is free: almost every point is fixed by no group element except `1`. -/
def IsFree (a : Γ → X → X) (μ : Measure X) : Prop := ∀ᵐ x ∂μ, ∀ g, a g x = x → g = 1

/-- The graph `K` is a graphing of the action: its set of edges is measurable, and for almost
every `x` the connected component of `x` is the orbit of `x`. -/
structure IsGraphing (a : Γ → X → X) (μ : Measure X) (K : SimpleGraph X) : Prop where
  measurableSet_adj : MeasurableSet {p : X × X | K.Adj p.1 p.2}
  reachable_iff : ∀ᵐ x ∂μ, ∀ y, K.Reachable x y ↔ ∃ g, a g x = y

/-- The action is treeable: it has a graphing `K` such that for almost every `x` no cycle of `K`
passes through `x`. -/
def IsTreeable (a : Γ → X → X) (μ : Measure X) : Prop :=
  ∃ K : SimpleGraph X, IsGraphing a μ K ∧ ∀ᵐ x ∂μ, ∀ c : K.Walk x x, ¬ c.IsCycle

/-- The cost of the action: the infimum over its graphings of half the mean number of neighbours. -/
noncomputable def cost (a : Γ → X → X) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (K : SimpleGraph X) (_ : IsGraphing a μ K),
    (∫⁻ x, ((K.neighborSet x).encard : ℝ≥0∞) ∂μ) / 2

end Definitions

/-- The Bernoulli shift of `Γ`: the action on `[0,1]^Γ` by `(g • z) h = z (g⁻¹ * h)`. -/
def shift (Γ : Type*) [Group Γ] (g : Γ) (z : Γ → unitInterval) : Γ → unitInterval :=
  fun h => z (g⁻¹ * h)

/-- The measure on `[0,1]^Γ`: the product of the Lebesgue measures on the factors. -/
noncomputable def shiftMeasure (Γ : Type*) : Measure (Γ → unitInterval) :=
  Measure.infinitePi fun _ => volume

-- END SHARED BLOCK

end TreeableNotStronglyTreeable
