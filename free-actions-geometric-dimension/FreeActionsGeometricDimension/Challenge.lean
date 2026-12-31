/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Do all free actions of a group have the same geometric dimension?

D. Gaboriau, *Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHÉS 95
(2002), page 98:

> Toutes les actions libres d'un groupe produisent-elles des relations de même dimension
> géométrique ?

(Do all free actions of a group produce relations of the same geometric dimension?) No.

* **Complex over the relation** (Definition 2.6 there): a measurable field of simplicial complexes
  on which the relation acts, discretely on the vertices. By Lemma 2.8 it embeds in the universal
  one, with vertices the pairs `(y, i)`, `y` in the orbit and `i ∈ ℕ`. `OrbitComplex` is such a
  subcomplex. **Lemma 2.8 is not formalized.** It is needed to read the lower bounds ("more than
  `1`") as statements about all complexes over the relation, not the upper bound "at most `1`".
* **Geometric dimension** (Definition 3.18): the least dimension of a contractible complex. Here the
  complex over almost every point is contractible, and `n` bounds all simplices; simplices that are
  too large lie over a null set in the paper and can be removed, so the least `n` is the same.
* The action is free and preserves a probability measure on a standard Borel space.
-/

@[expose] public section
-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Defs.lean`)

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace FreeActionsGeometricDimension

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

end Definitions

/-- The Bernoulli shift of `Γ`: the action on `[0,1]^Γ` by `(g • z) h = z (g⁻¹ * h)`. -/
def shift (Γ : Type*) [Group Γ] (g : Γ) (z : Γ → unitInterval) : Γ → unitInterval :=
  fun h => z (g⁻¹ * h)

/-- The measure on `[0,1]^Γ`: the product of the Lebesgue measures on the factors. -/
noncomputable def shiftMeasure (Γ : Type*) : Measure (Γ → unitInterval) :=
  Measure.infinitePi fun _ => volume

/-! ### The geometric dimension -/

section GeometricDimension

/-- A measurable family of simplicial complexes on the orbits of the maps `a`. A vertex is a pair
`(y, i)` with `y ∈ X` and `i ∈ ℕ`. The set `faces` has the simplices, as finite sets of vertices.
All vertices of a simplex lie over one orbit.

This is Gaboriau's simplicial complex over the relation (2002, Definition 2.6), embedded in the
universal one (Lemma 2.8, which is not formalized). -/
structure OrbitComplex {Γ X : Type*} [MeasurableSpace X] (a : Γ → X → X) where
  /-- The simplices. -/
  faces : Set (Finset (X × ℕ))
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  mem_of_subset : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces
  same_orbit : ∀ s ∈ faces, ∀ p ∈ s, ∀ q ∈ s, ∃ g, a g p.1 = q.1
  measurableSet_faces : ∀ n : ℕ,
    MeasurableSet {v : Fin (n + 1) → X × ℕ | ∃ s ∈ faces, (s : Set (X × ℕ)) = Set.range v}

/-- A point of the complex over `x`, by its barycentric coordinates: they are not negative, their
sum is `1`, and the vertices with a positive coordinate form a simplex over the orbit of `x`. -/
structure OrbitComplex.Point {Γ X : Type*} [MeasurableSpace X] {a : Γ → X → X}
    (K : OrbitComplex a) (x : X) where
  /-- The barycentric coordinates. -/
  coord : X × ℕ →₀ ℝ
  nonneg : ∀ p, 0 ≤ coord p
  sum_eq_one : (coord.sum fun _ r => r) = 1
  support_mem : coord.support ∈ K.faces
  mem_orbit : ∀ p ∈ coord.support, ∃ g, a g x = p.1

/-- The weak topology of a simplicial complex: a set is open if for every finite set `s` of vertices
its trace on the points supported in `s` is open there. -/
instance OrbitComplex.topologicalSpace {Γ X : Type*} [MeasurableSpace X] {a : Γ → X → X}
    (K : OrbitComplex a) (x : X) : TopologicalSpace (K.Point x) :=
  ⨆ s : Finset (X × ℕ), TopologicalSpace.coinduced
    (Subtype.val : {v : K.Point x // v.coord.support ⊆ s} → K.Point x)
    (TopologicalSpace.induced
      (fun (v : {v : K.Point x // v.coord.support ⊆ s}) (p : X × ℕ) => v.1.coord p) inferInstance)

/-- The action has geometric dimension at most `n`: there is a measurable family of simplicial
complexes on its orbits, of dimension at most `n`, such that the complex over almost every `x` is
contractible. -/
def GeometricDimensionLE {Γ X : Type*} [MeasurableSpace X] (a : Γ → X → X) (μ : Measure X)
    (n : ℕ) : Prop :=
  ∃ K : OrbitComplex a, (∀ s ∈ K.faces, s.card ≤ n + 1) ∧ ∀ᵐ x ∂μ, ContractibleSpace (K.Point x)

/-- The geometric dimension of the action: the least such `n`, and `⊤` if there is none. -/
noncomputable def geometricDimension {Γ X : Type*} [MeasurableSpace X] (a : Γ → X → X)
    (μ : Measure X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : GeometricDimensionLE a μ n), (n : ℕ∞)

end GeometricDimension

-- END SHARED BLOCK

/-- **Gaboriau (2002, page 98).** No: free actions of one group can have different geometric
dimensions. There is a finitely presented group `Γ` with a free action on a standard probability
space of geometric dimension `1`, while its Bernoulli shift, also free, has dimension more than `1`.
-/
theorem geometric_dimension_depends_on_action :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : Γ → X → X),
      IsAction a μ ∧ IsFree a μ ∧ geometricDimension a μ = 1) ∧
    IsAction (shift Γ) (shiftMeasure Γ) ∧ IsFree (shift Γ) (shiftMeasure Γ) ∧
      1 < geometricDimension (shift Γ) (shiftMeasure Γ) := by
  sorry

/-- An action of a countable group has geometric dimension at most `1` exactly if it is
treeable. -/
theorem geometricDimensionLE_one_iff {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} {a : Γ → X → X}
    (ha : IsAction a μ) : GeometricDimensionLE a μ 1 ↔ IsTreeable a μ := by
  sorry

/-- A free action of dimension `0` exists only for finite groups. -/
theorem finite_of_geometricDimensionLE_zero {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : Γ → X → X} (ha : IsAction a μ) (hfree : IsFree a μ)
    (h : GeometricDimensionLE a μ 0) : Finite Γ := by
  sorry

end FreeActionsGeometricDimension
