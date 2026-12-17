/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingDiameter.Main

/-!
# Mixing time and diameter of transitive graphs

The three theorems of the file `Challenge`. The proofs, by file:

* `Walk`: the lazy walk on a finite connected graph, and its convergence.
* `Product`: Chebyshev's inequality for independent terms.
* `Cayley`: the walk on a Cayley graph.
* `Trips`: the walk on the ring with the coins of the switches averaged out. Every lamp remembers
  its first state until the walker has made many trips between opposite places of the ring.
* `Lamps`, `Rounds`: the group, its four generators, and the diameter of its Cayley graph.
* `Main`: the event that tells the walk from the uniform distribution, and the three theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace MixingDiameter

/-- **The answer to Question 8 is no.** There is no constant `c` such that the mixing time of the
lazy simple random walk is at most `c Δ diam²(G)`, for all finite connected transitive graphs `G`
with vertex degree `Δ` and at least two vertices. -/
theorem no_universal_constant :
    ¬∃ c : ℝ, ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (Δ : ℕ),
      G.Connected → IsTransitive G → HasDegree G Δ →
        (mixingTime G (1 / 4) : ℝ) ≤ c * Δ * (G.diam : ℝ) ^ 2 :=
  not_exists_constant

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
                (mixingTime (SimpleGraph.mulCayley S) ε : ℝ) :=
  exists_slow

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
        (t : ℝ) ≤ κ * (mixingTime G (1 / 4) : ℝ) → c * t / Δ ≤ meanSquareDistance G t x :=
  not_exists_linear_bound hκ

end MixingDiameter
