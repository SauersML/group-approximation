/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Defs

/-!
# Shortest routes in planar proximity networks have the exponents 1/3 and 2/3

David Aldous asks, in a public list of open problems, for a proximity graph on a Poisson process in
the plane: if `D_r` is the length of the shortest route between two vertices at distance `r`, and
`T_r` the largest distance of this route from the straight segment between its ends, what are the
orders of magnitude of `T_r` and of `Var D_r`?
<https://www.stat.berkeley.edu/~aldous/Research/OP/random_proximity.html>

`KPZStatement` is the answer: `sd D_r` has order `r ^ (1/3)` and `T_r` has order
`r ^ (2/3)`, both for the two points nearest to `0` and `r`, and for two points put at `0` and `r`.
`PoissonProcessExists` says that the assumption on the random points can be satisfied.

While the proof is unfinished, the two statements are propositions and this file proves nothing.
`Solution` proves `PoissonProcessExists`; `KPZStatement` is open.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace ProximityRoutesKPZ

universe u

/-- **Exact orders.** For every template graph (Gabriel graph, relative neighbourhood graph,
beta-skeletons with `1 ≤ β ≤ 2`) and for the Delaunay triangulation on a Poisson process of rate
`1`, shortest routes have length fluctuations of order `r ^ (1/3)` and stray by order
`r ^ (2/3)`. The constant `μ > 1` depends on the network only. -/
def KPZStatement : Prop :=
  ∀ E : Set ℂ → ℂ → ℂ → Prop, IsNetworkRule E →
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
      ExponentsHold P μ E (fun _ a => ω a) (fun _ a => nearest (ω a) 0)
          (fun r a => nearest (ω a) (r : ℂ)) ∧
        ExponentsHold P μ E (fun r a => ω a ∪ {0, (r : ℂ)}) (fun _ _ => {0})
          (fun r _ => {(r : ℂ)})

/-- A Poisson point process of rate `1` in the plane exists. -/
def PoissonProcessExists : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ω : Ω → Set ℂ), IsPoissonProcess P ω

end ProximityRoutesKPZ
