/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Shortest routes in planar proximity networks have the exponents 1/3 and 2/3

David Aldous asks, in a public list of open problems, for a proximity graph on a Poisson process in
the plane: if `D_r` is the length of the shortest route between two vertices at distance `r`, and
`T_r` the largest distance of this route from the straight segment between its ends, what are the
orders of magnitude of `T_r` and of `Var D_r`?
<https://www.stat.berkeley.edu/~aldous/Research/OP/random_proximity.html>

`kpz_exponents` states the answer: `sd D_r` has order `r ^ (1/3)` and `T_r` has order
`r ^ (2/3)`, both for the two points nearest to `0` and `r`, and for two points put at `0` and `r`.
`exists_poissonProcess` shows that the assumption on the random points can be satisfied.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `ProximityRoutesKPZ/Challenge.lean` and `ProximityRoutesKPZ/Defs.lean`)

set_option autoImplicit false

open MeasureTheory
open scoped Nat ComplexConjugate

namespace ProximityRoutesKPZ

universe u

/-! ### The random points -/

/-- The random set `ω` of points of the plane `ℂ` is a Poisson point process of rate `1` for the
probability `P`: it has finitely many points in every disc, the number of its points in a bounded
Borel set is a random variable, and for finitely many disjoint bounded Borel sets these numbers are
independent Poisson variables whose means are the areas. -/
structure IsPoissonProcess {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (ω : Ω → Set ℂ) :
    Prop where
  locallyFinite : ∀ (a : Ω) (R : ℝ), (ω a ∩ Metric.closedBall 0 R).Finite
  measurable_count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A →
    Measurable fun a => (ω a ∩ A).ncard
  law : ∀ (n : ℕ) (A : Fin n → Set ℂ), (∀ j, MeasurableSet (A j)) →
    (∀ j, Bornology.IsBounded (A j)) → Pairwise (Function.onFun Disjoint A) → ∀ k : Fin n → ℕ,
      P {a | ∀ j, (ω a ∩ A j).ncard = k j} =
        ∏ j, ENNReal.ofReal
          (Real.exp (-(volume (A j)).toReal) * (volume (A j)).toReal ^ (k j) / ((k j)! : ℝ))

/-! ### The networks -/

/-- A template, drawn for the two points `-1` and `1`: a convex open set, symmetric in both axes,
which contains the open disc with diameter `[-1, 1]` and lies in the lune of `-1` and `1`. -/
structure IsTemplate (S : Set ℂ) : Prop where
  convex : Convex ℝ S
  isOpen : IsOpen S
  neg_mem : ∀ z ∈ S, -z ∈ S
  conj_mem : ∀ z ∈ S, conj z ∈ S
  disc_subset : Metric.ball (0 : ℂ) 1 ⊆ S
  subset_lune : S ⊆ Metric.ball (-1 : ℂ) 2 ∩ Metric.ball (1 : ℂ) 2

/-- The template moved by the similarity which takes `-1` to `x` and `1` to `y`. -/
noncomputable def region (S : Set ℂ) (x y : ℂ) : Set ℂ := (fun z => (x + y) / 2 + (y - x) / 2 * z) '' S

/-- Two points are joined when their template holds no point of `V`. The Gabriel graph, the relative
neighbourhood graph and the beta-skeletons with `1 ≤ β ≤ 2` are of this kind. -/
def templateAdj (S : Set ℂ) (V : Set ℂ) (x y : ℂ) : Prop := x ≠ y ∧ Disjoint (region S x y) V

/-- The Delaunay triangulation: some open disc with `x` and `y` on its boundary holds no point of
`V`. -/
def delaunayAdj (V : Set ℂ) (x y : ℂ) : Prop :=
  x ≠ y ∧ ∃ (o : ℂ) (ρ : ℝ), dist o x = ρ ∧ dist o y = ρ ∧ Disjoint (Metric.ball o ρ) V

/-- The rules covered: every template graph, and the Delaunay triangulation. -/
def IsNetworkRule (E : Set ℂ → ℂ → ℂ → Prop) : Prop :=
  (∃ S, IsTemplate S ∧ E = templateAdj S) ∨ E = delaunayAdj

/-! ### Routes -/

/-- The Euclidean length of the polygonal line through the points of a list. -/
noncomputable def pathLength : List ℂ → ℝ
  | x :: y :: l => dist x y + pathLength (y :: l)
  | _ => 0

/-- `l` is a route of the network on `V` from a point of `s` to a point of `t`. -/
structure Connects (E : Set ℂ → ℂ → ℂ → Prop) (V s t : Set ℂ) (l : List ℂ) : Prop where
  mem : ∀ v ∈ l, v ∈ V
  chain : l.IsChain (E V)
  head : ∃ x ∈ s, l.head? = some x
  last : ∃ y ∈ t, l.getLast? = some y

/-- The length of a shortest route. -/
noncomputable def routeDist (E : Set ℂ → ℂ → ℂ → Prop) (V s t : Set ℂ) : ℝ :=
  sInf (pathLength '' {l | Connects E V s t l})

/-- How far a route strays from the straight segment between its two ends. The distance from a
segment is convex, so the largest value along the roads is taken at a vertex. -/
noncomputable def wandering (l : List ℂ) : ℝ :=
  sSup ((fun v => Metric.infDist v (segment ℝ (l.headD 0) (l.getLastD 0))) '' {v | v ∈ l})

/-- The points of `V` nearest to `y`. -/
def nearest (V : Set ℂ) (y : ℂ) : Set ℂ := {x | x ∈ V ∧ ∀ v ∈ V, dist y x ≤ dist y v}

/-! ### The statement -/

/-- At distance `r`, the network is built on `V r`, and routes go from `s r` to `t r`. The length
`D_r` of the shortest route has standard deviation of order `r ^ (1/3)` and mean
`μ r + O(r ^ (1/3))`; and with probability at least `1 - ε` there is a shortest route and every
shortest route strays from the straight segment by a distance of order `r ^ (2/3)`. -/
structure ExponentsHold {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ)
    (E : Set ℂ → ℂ → ℂ → Prop) (V s t : ℝ → Ω → Set ℂ) : Prop where
  length : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ r₀,
    let D : Ω → ℝ := fun a => routeDist E (V r a) (s r a) (t r a)
    MemLp D 2 P ∧
      c * r ^ (1 / 3 : ℝ) ≤ Real.sqrt (ProbabilityTheory.variance D P) ∧
      Real.sqrt (ProbabilityTheory.variance D P) ≤ C * r ^ (1 / 3 : ℝ) ∧
      |(∫ a, D a ∂P) - μ * r| ≤ C * r ^ (1 / 3 : ℝ)
  wandering : ∀ ε > (0 : ℝ), ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ r ≥ r₀,
    P {a | ¬ ((∃ l, Connects E (V r a) (s r a) (t r a) l ∧
              pathLength l = routeDist E (V r a) (s r a) (t r a)) ∧
          ∀ l, Connects E (V r a) (s r a) (t r a) l →
            pathLength l = routeDist E (V r a) (s r a) (t r a) →
            c * r ^ (2 / 3 : ℝ) ≤ wandering l ∧ wandering l ≤ C * r ^ (2 / 3 : ℝ))}
      ≤ ENNReal.ofReal ε

end ProximityRoutesKPZ

-- END SHARED BLOCK

namespace ProximityRoutesKPZ

universe u

/-- **Exact orders.** For every template graph (Gabriel graph, relative neighbourhood graph,
beta-skeletons with `1 ≤ β ≤ 2`) and for the Delaunay triangulation on a Poisson process of rate
`1`, shortest routes have length fluctuations of order `r ^ (1/3)` and stray by order
`r ^ (2/3)`. The constant `μ > 1` depends on the network only. -/
theorem kpz_exponents (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
      ExponentsHold P μ E (fun _ a => ω a) (fun _ a => nearest (ω a) 0)
          (fun r a => nearest (ω a) (r : ℂ)) ∧
        ExponentsHold P μ E (fun r a => ω a ∪ {0, (r : ℂ)}) (fun _ _ => {0})
          (fun r _ => {(r : ℂ)}) := by
  sorry

/-- A Poisson point process of rate `1` in the plane exists. -/
theorem exists_poissonProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ω : Ω → Set ℂ), IsPoissonProcess P ω := by
  sorry

end ProximityRoutesKPZ
