---
rg: 2
id: rate-one-percolates-if-neighbours-rarely-touch-proof
kind: route
title: "Every merger gives one neighbour of a region those neighbours it did not know, so the mean size of a region obeys two exact equations, and it reaches a positive share of all vertices in bounded time if strangers stay in the majority"
target: rate-one-percolates-if-neighbours-rarely-touch
requires: []
---

The notation and the numbers (a) to (d) are those of the claim.

**(a)** A merger of `A` and `B` adds `(|A|+|B|)^2 - |A|^2 - |B|^2 = 2|A||B|` to `Σ|A|^2`. Every adjacent pair has rate 1, and the sum of `2|A||B|` over unordered adjacent pairs is `Σ_A |A| u_A`. This is `χ' = S`.

`Σ_A |A| u_A` is the sum of `|A||C|` over ordered adjacent pairs. When `A` and `B` merge, the pair itself is lost, which costs `2|A||B|`. For a common neighbour `C` nothing changes: before, `C` contributes `2|A||C| + 2|B||C|`, and afterwards `2(|A|+|B|)|C|`. A neighbour `C ≠ B` of `A` that is not adjacent to `B` contributes `2|B||C|` more than before, and a neighbour `C ≠ A` of `B` that is not adjacent to `A` contributes `2|A||C|` more. We sum over all unordered adjacent pairs. The losses give `-Σ_A |A| u_A`. The gains give `2|B||C|` for every `A` and every ordered pair of different, not adjacent neighbours `B, C` of `A`. This is `S' = 2W - S`. On a finite graph there are finitely many states, so all these expectations are differentiable.

**(b)** Suppose `χ(T) < δN`. As `χ` is nondecreasing, the assumption holds on `[t_0, T]`. There `(S e^t)' = 2W e^t ≥ 0`, so `S > 0`, and

`(log(S e^t))' = 2W/S ≥ (1 + 2ε(χ)) S/χ = (1 + 2ε(χ)) (log χ)'`.

We integrate from `t_0` to `t`. This gives `χ' = S ≥ S_0 e^{-(t-t_0)} (χ/χ_0) G(χ)`. We divide by `χ G(χ)` and integrate from `t_0` to `T`:

`∫_{χ_0}^{χ(T)} dx/(x G(x)) ≥ (S_0/χ_0) (1 - e^{-(T-t_0)}) = J`,

by the choice of `T`. But the left side is less than `J`, because `χ(T)` is finite. So `χ(T) ≥ δN`. The size of the region of a random vertex is at most `N` and has mean at least `δN`, so it is at least `δN/2` with probability at least `δ/2`.

**(c)** By definition `W = (1-q) (1/N) E Σ_A u_A^2`. By the Cauchy-Schwarz inequality `(E Σ_A |A| u_A)^2 ≤ E Σ_A |A|^2 · E Σ_A u_A^2`, so `(1/N) E Σ_A u_A^2 ≥ S^2/χ`.

**(d)** Let `a_0 = 1` and `a_k = 2a_{k-1} + 3`. A cube of level `k ≥ 1` has side `a_k`. It contains `2^d` cubes of level `k-1`, separated from each other and from the outside by walls of thickness 1. The *region* of a cube of level `k ≥ 1` is the cube without these `2^d` cubes, that is, the union of its walls. The region of a cube of level 0 is its only cell. All regions are finite and connected, because `d ≥ 2`.

Choose a cell of a cube of level `K` uniformly at random as the origin, and let `K → ∞`. A random cell of a cube of level `k` lies in its walls with probability `1 - (2a_{k-1}/a_k)^d ≤ 3d/a_k`, and the sum of these numbers over `k` is finite. So the level of the region of the origin stays bounded in probability. In its cube of level `k` the origin has a uniform position, so its distance from the boundary is at most `R` with probability at most `2dR/a_k`, and this sum is finite, too. So the pattern in every ball around the origin converges in total variation. The limit is a stationary partition of `Z^d`, in which each cell lies in a finite region and in an infinite sequence of cubes, each inside the next, that fill `Z^d`.

The region of a cube touches only the regions of its `2^d` cubes of the level below and the region of the cube around it. So the graph of the regions is a tree with bounded degrees. In a tree two adjacent clusters are joined by exactly one edge. So the edges are used independently of each other, each with probability `1 - e^{-t}` by time `t`. An infinite cluster contains an infinite path without repetitions. After a step down the only way up is the region from which the path came, so it goes on downwards and ends at level 0. So the path goes up for ever, and all edges from some region upwards have been used. For each region this has probability 0, and there are countably many regions. As clusters only grow, it is enough to consider integer times. ∎
