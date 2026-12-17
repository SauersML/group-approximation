import GroupApproximation.TuckerDrob.Statement

/-!
# Treeable actions and treeable groups: definitions and statements

This file has the definitions and three statements. Nothing is proved here.

`TreeabilityGoesUp` answers Problem 3.29 of P. J. Burton and A. S. Kechris, *Weak containment of
measure preserving group actions*, arXiv:1611.07921:

> Let `a, b ∈ FR(Γ, X, μ)`, `a ≼ b` and assume that `E_a` is treeable. Is `E_b` treeable?

`NotAllTreeableStronglyTreeable` answers Question 2.61 of D. Gaboriau's lecture notes *Around the orbit
equivalence theory, measure equivalence, cost and ℓ² Betti numbers*, "Can you find treeable but
non-strongly treeable groups?", and Question VI.2 of D. Gaboriau, *Coût des relations d'équivalence et
des groupes*, Invent. Math. 139 (2000). In that paper a group is called *arborable* if all its free
actions are treeable; this is *strongly treeable* here. `TreeableNotStronglyTreeable` is the stronger
result: it names the action that is not treeable, the Bernoulli shift, and gives bounds for the costs.

## How the words are read

* **Action**: `PMPAction Γ μ` of `GroupApproximation.TuckerDrob.Statement`, a map `Γ → X → X` that
  satisfies the two laws of an action and preserves the measure `μ`. In the statements `Γ` is a
  countable group, `X` is a standard Borel space and `μ` is a probability measure.
* **Free**: for almost every point `x`, only `1` fixes `x`.
* **Graphing** of an action: a graph on the space (`SimpleGraph` of Mathlib) whose set of edges is
  measurable and whose connected components are the orbits, up to a null set.
* **Treeing**: a graphing without cycles, up to a null set. So almost every orbit is a tree. If the
  orbits are single points, the graph without edges is a treeing.
* **Treeable** action: it has a treeing. **Treeable** group: one of its free actions is treeable.
  **Strongly treeable** group: all its free actions are treeable.
* **Cost**: the cost of a graph is half of the mean number of neighbours of a point; the cost of an
  action is the infimum over its graphings. Cost is due to G. Levitt and D. Gaboriau; for graphs it is
  written like this in A. S. Kechris and B. D. Miller, *Topics in orbit equivalence*, Chapter III.
* **Weakly contained** and **Bernoulli shift** `[0,1]^Γ`: `WeaklyContained` and `bernoulliShift` of
  `GroupApproximation.TuckerDrob.Statement`.

For actions that are not free the first statement is false: the trivial action of `F₂ × ℤ` on `[0,1]`
is treeable, and it is weakly contained in its product with a free action, which is not treeable.
-/

set_option autoImplicit false

namespace GroupApproximation.Treeable

open MeasureTheory TuckerDrob
open scoped ENNReal

section Definitions

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The orbit of the point `x`. -/
def orbit (a : PMPAction Γ μ) (x : X) : Set X := Set.range fun g => a.act g x

/-- The action is free: for almost every `x` no group element but `1` fixes `x`. -/
def IsFree (a : PMPAction Γ μ) : Prop := ∀ᵐ x ∂μ, ∀ g, a.act g x = x → g = 1

/-- The graph `K` is a *graphing* of the action `a`: its set of edges is measurable, and for almost
every `x` the connected component of `x` is the orbit of `x`. So up to a null set there are no edges
between different orbits. -/
structure IsGraphing (a : PMPAction Γ μ) (K : SimpleGraph X) : Prop where
  measurableSet_adj : MeasurableSet {p : X × X | K.Adj p.1 p.2}
  reachable_iff : ∀ᵐ x ∂μ, ∀ y, K.Reachable x y ↔ y ∈ orbit a x

/-- The graph `K` is a *treeing* of the action `a`: it is a graphing, and for almost every `x` no
cycle of `K` passes through `x`. -/
structure IsTreeing (a : PMPAction Γ μ) (K : SimpleGraph X) : Prop extends IsGraphing a K where
  no_cycle : ∀ᵐ x ∂μ, ∀ c : K.Walk x x, ¬ c.IsCycle

/-- The action `a` is *treeable*. -/
def IsTreeable (a : PMPAction Γ μ) : Prop := ∃ K : SimpleGraph X, IsTreeing a K

/-- The cost of a graph on a measure space: half of the integral of the number of neighbours. -/
noncomputable def graphCost (μ : Measure X) (K : SimpleGraph X) : ℝ≥0∞ :=
  (∫⁻ x, ((K.neighborSet x).encard : ℝ≥0∞) ∂μ) / 2

/-- The cost of the action `a`: the infimum of the costs of its graphings. -/
noncomputable def cost (a : PMPAction Γ μ) : ℝ≥0∞ :=
  ⨅ (K : SimpleGraph X) (_ : IsGraphing a K), graphCost μ K

end Definitions

/-- The group `Γ` is *treeable*: some free action of `Γ` on a standard probability space that
preserves the measure is treeable. -/
def IsTreeableGroup (Γ : Type) [Group Γ] [Countable Γ] : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (a : PMPAction Γ μ), IsFree a ∧ IsTreeable a

/-- The group `Γ` is *strongly treeable*: all free actions of `Γ` on standard probability spaces that
preserve the measure are treeable. -/
def IsStronglyTreeableGroup (Γ : Type) [Group Γ] [Countable Γ] : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : PMPAction Γ μ), IsFree a → IsTreeable a

/-- **Treeability goes up under weak containment.** If a free action `a` is treeable and weakly
contained in the free action `b`, then `b` is treeable. -/
def TreeabilityGoesUp : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (a : PMPAction Γ μ) (b : PMPAction Γ ν),
    IsFree a → IsFree b → IsTreeable a → WeaklyContained a b → IsTreeable b

/-- **A treeable group need not be strongly treeable.** There is a finitely presented group `Γ` with
a free treeable action of cost less than `3`, whose Bernoulli shift `[0,1]^Γ` is free, has cost at least
`3` and is not treeable. -/
def TreeableNotStronglyTreeable : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : PMPAction Γ μ), IsFree a ∧ IsTreeable a ∧ cost a < 3) ∧
    IsFree (bernoulliShift Γ) ∧ 3 ≤ cost (bernoulliShift Γ) ∧ ¬ IsTreeable (bernoulliShift Γ)

/-- **Not every treeable group is strongly treeable**, not even among the finitely presented groups. -/
def NotAllTreeableStronglyTreeable : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    IsTreeableGroup Γ ∧ ¬ IsStronglyTreeableGroup Γ

end GroupApproximation.Treeable
