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

-- BEGIN SHARED BLOCK (byte-identical in `MixingDiameter/Challenge.lean` and `MixingDiameter/Defs.lean`)

set_option autoImplicit false

namespace MixingDiameter

universe u

variable {V : Type u}

/-- A graph is **transitive** if for any two vertices there is an automorphism of the graph that
maps the first one to the second one. -/
def IsTransitive (G : SimpleGraph V) : Prop := ∀ x y : V, ∃ φ : G ≃g G, φ x = y

variable [Fintype V]

open scoped Classical in
/-- The graph has the **vertex degree** `Δ`: every vertex has exactly `Δ` neighbours. -/
def HasDegree (G : SimpleGraph V) (Δ : ℕ) : Prop := ∀ x : V, G.degree x = Δ

open scoped Classical in
/-- The transition matrix of the **simple random walk**: from `x` the walk goes to each neighbour
of `x` with probability `1 / deg(x)`. -/
noncomputable def simpleWalk (G : SimpleGraph V) : Matrix V V ℝ := fun x y =>
  if G.Adj x y then 1 / (G.degree x : ℝ) else 0

open scoped Classical in
/-- The transition matrix of the **lazy simple random walk**, `(I + P) / 2`: with probability `1/2`
the walk stays where it is, otherwise it makes a step of the simple random walk `P`. -/
noncomputable def lazyWalk (G : SimpleGraph V) : Matrix V V ℝ := (1 / 2 : ℝ) • (1 + simpleWalk G)

open scoped Classical in
/-- The **stationary distribution** `π(x) = deg(x) / (2 |E|)`. For a transitive graph this is the
uniform distribution. -/
noncomputable def stationary (G : SimpleGraph V) (x : V) : ℝ :=
  (G.degree x : ℝ) / (2 * (G.edgeFinset.card : ℝ))

/-- The **total variation distance** `max |μ(A) - ν(A)|`, over all events `A`. -/
noncomputable def totalVariation (μ ν : V → ℝ) : ℝ :=
  ⨆ A : Finset V, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x|

open scoped Classical in
/-- The **distance from stationarity** `d(t) = max ‖P^t(x, ·) - π‖`, over all starting points `x`,
for the lazy walk `P`. -/
noncomputable def distance (G : SimpleGraph V) (t : ℕ) : ℝ :=
  ⨆ x : V, totalVariation (fun y => (lazyWalk G ^ t) x y) (stationary G)

open scoped Classical in
/-- The **mean squared distance** `E[dist(X₀, X_t)²]` of the lazy walk `X` from its starting point
`X₀ = x` after `t` steps. -/
noncomputable def meanSquareDistance (G : SimpleGraph V) (t : ℕ) (x : V) : ℝ :=
  ∑ y, (lazyWalk G ^ t) x y * (G.dist x y : ℝ) ^ 2

/-- The **mixing time** `t_mix(ε) = min {t : d(t) ≤ ε}`. The book writes `t_mix` for `t_mix(1/4)`.
For a connected graph with at least two vertices and for `ε > 0` there is such a `t`; this is the
theorem `exists_distance_le` in the file `Walk`. -/
noncomputable def mixingTime (G : SimpleGraph V) (ε : ℝ) : ℕ := sInf {t : ℕ | distance G t ≤ ε}

-- END SHARED BLOCK

end MixingDiameter
