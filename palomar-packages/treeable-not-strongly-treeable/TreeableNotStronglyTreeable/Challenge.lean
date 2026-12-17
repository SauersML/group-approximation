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
# A treeable group that is not strongly treeable

D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent. Math. 139 (2000), page 80,
Question VI.2, on free actions of countable groups that preserve a probability measure:

> Existe-t-il des groupes dont certaines actions seraient arborables et d'autres non ?

(Are there groups some of whose actions are treeable and others are not?) Yes: some finitely
presented group `Γ` has a free treeable action, but its Bernoulli shift, also free, is not treeable.
The lower bound for the cost follows the method of OpenAI, *A group without fixed price* (2026).

* **Treeable** action: there is a graph with a measurable set of edges whose connected components
  are the orbits and which has no cycles, up to a null set. (A *group* is "arborable" in the paper
  if all its free actions are treeable; this is now called strongly treeable.)
* **Space**: in the paper `[0,1]`, here `X` is any standard probability space. This is the same, as
  `Γ` is infinite, so a space with a free action of it has no atoms. `[0,1]^Γ` with `shiftMeasure`
  is a standard probability space too, since `Γ` is countable.
* **Cost** (G. Levitt, D. Gaboriau): the infimum of half the mean number of neighbours, over all
  graphs whose components are the orbits. The paper writes graphs as families of partial maps; the
  form used here is in A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Chapter III.
-/

@[expose] public section
-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Defs.lean`)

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

/-- **Gaboriau, Question VI.2.** Yes: there is a finitely presented group `Γ` with a free treeable
action of cost less than `3` on a standard probability space, and this action maps onto the
Bernoulli shift of `Γ`, which is a free action of cost at least `3` and is not treeable. -/
theorem question_VI_2 :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : Γ → X → X),
      IsAction a μ ∧ IsFree a μ ∧ IsTreeable a μ ∧ cost a μ < 3 ∧
      ∃ π : X → Γ → unitInterval, MeasurePreserving π μ (shiftMeasure Γ) ∧
        ∀ g x, π (a g x) = shift Γ g (π x)) ∧
    IsAction (shift Γ) (shiftMeasure Γ) ∧ IsFree (shift Γ) (shiftMeasure Γ) ∧
      ¬ IsTreeable (shift Γ) (shiftMeasure Γ) ∧ 3 ≤ cost (shift Γ) (shiftMeasure Γ) := by
  sorry

end TreeableNotStronglyTreeable
