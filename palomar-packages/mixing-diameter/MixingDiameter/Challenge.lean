/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Mixing time and diameter of transitive graphs

The question is Question 8 in D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov
Chains and Mixing Times*, second edition (2017), Chapter 26, page 361:

> For lazy simple random walk on a transitive graph `G` with vertex degree `Δ`, does there exist a
> universal constant `c` such that the mixing time is at most `c · Δ · diam²(G)`?

The answer is no (`no_universal_constant`), already for Cayley graphs of degree `4`. For them the
mixing time can be at least of the order of `diam² log diam` (`exists_slow_cayleyGraph`). A
consequence is that the mean squared distance of the walk from its starting point has no linear
lower bound until the mixing time (`no_linear_bound_until_mixing`).

## How the words of the question are read

* **Graph.** All graphs are finite and connected. The book does not say it at this place, but the
  diameter and the convergence to the stationary distribution need it. They have at least two
  vertices, because the simple random walk is not defined on a single vertex without edges.
* **Lazy simple random walk, stationary distribution, total variation, mixing time** (`lazyWalk`,
  `stationary`, `totalVariation`, `mixingTime`): as in Chapters 1 and 4 of the book. The mixing time
  is the first time at which the distance from stationarity in total variation, for the worst
  starting point, is at most `1/4`. The second theorem holds for all thresholds between `0` and `1`.
* **Transitive** (`IsTransitive`): the automorphisms of the graph act transitively on the vertices.
  Every Cayley graph has this property. All vertices of a transitive graph have the same number of
  neighbours; this number is the vertex degree (`HasDegree`).

## Limits

* The second theorem is a lower bound for some graphs. Nothing is stated about an upper bound.
* The third theorem is about times up to a multiple of the mixing time. It says nothing about times
  up to a small multiple of `diam²`.
* No human expert has reviewed this work.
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

/-- **The answer to Question 8 is no.** There is no constant `c` such that the mixing time of the
lazy simple random walk is at most `c Δ diam²(G)`, for all finite connected transitive graphs `G`
with vertex degree `Δ` and at least two vertices. -/
theorem no_universal_constant :
    ¬∃ c : ℝ, ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (Δ : ℕ),
      G.Connected → IsTransitive G → HasDegree G Δ →
        (mixingTime G (1 / 4) : ℝ) ≤ c * Δ * (G.diam : ℝ) ^ 2 := by
  sorry

/-- **Cayley graphs of degree `4` that need at least the order of `D² log D` steps**, where `D` is
the diameter. There is a constant `c > 0` such that for every threshold `ε` strictly between `0` and
`1` there are finite connected Cayley graphs of degree `4`, with arbitrarily large diameter `D`,
whose mixing time `t_mix(ε)` is at least `c D² log D`. In Mathlib's `SimpleGraph.mulCayley S` two
different elements `x` and `y` are neighbours if `x * s = y` or `y * s = x` for some `s` in `S`. -/
theorem exists_slow_cayleyGraph :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ,
      ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (S : Set Γ),
        (SimpleGraph.mulCayley S).Connected ∧ HasDegree (SimpleGraph.mulCayley S) 4 ∧
          n ≤ (SimpleGraph.mulCayley S).diam ∧
            c * ((SimpleGraph.mulCayley S).diam : ℝ) ^ 2 *
              Real.log ((SimpleGraph.mulCayley S).diam : ℝ) ≤
                (mixingTime (SimpleGraph.mulCayley S) ε : ℝ) := by
  sorry

/-- **No linear lower bound for the mean squared distance until the mixing time.** J. R. Lee and
Y. Peres (*Harmonic maps on amenable groups and a diffusive lower bound for random walks*, Ann.
Probab. 41 (2013), Remark 2.4) write about finite transitive graphs: "One might conjecture that
`E[dist(X₀, X_t)²]` continues to have a linear lower bound until the mixing time." Let `κ > 0`, as
small as one likes. There is no constant `c > 0` such that the mean squared distance after `t` steps
is at least `c t / Δ`, for all finite connected transitive graphs `G` with vertex degree `Δ`, all
starting points and all times `t` with `Δ ≤ t ≤ κ t_mix`. -/
theorem no_linear_bound_until_mixing {κ : ℝ} (hκ : 0 < κ) :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (Δ : ℕ),
      G.Connected → IsTransitive G → HasDegree G Δ → ∀ (x : V) (t : ℕ), Δ ≤ t →
        (t : ℝ) ≤ κ * (mixingTime G (1 / 4) : ℝ) → c * t / Δ ≤ meanSquareDistance G t x := by
  sorry

end MixingDiameter
