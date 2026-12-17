---
rg: 2
id: rate-one-percolates-if-neighbours-rarely-touch-proof
kind: route
title: "Two exact equations for the mean region size and the mean mass of the neighbours give a differential inequality that blows up; a tree of nested cubes never percolates"
target: rate-one-percolates-if-neighbours-rarely-touch
requires: []
---

Notation and parts (a) to (f) as in `rate-one-percolates-if-neighbours-rarely-touch`.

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

**(e)** While `x` and `y` are in different regions, these two regions merge at rate 1 if they are adjacent, and at rate 0 if not. No other merger brings `x` and `y` into the same region. So the probability that they are still in different regions decreases at most at rate 1 times itself, whatever the state at time `s` was. This gives the first statement. Among `k` vertices in `j` different regions there are `j(j-1)/2` pairs of regions, each with rate 1 or 0, and each merger lowers the number by at most 1. So the number goes from `j` to `j-1` at rate at most `j(j-1)/2`, which is the rate of Kingman's coalescent. As both chains only go down in steps of 1, they can be coupled so that Kingman's is never larger. Finally, `χ(t)/N` is the probability that two independent uniform vertices lie in the same region. They are equal with probability `1/N`. Otherwise they start in different regions, and the first statement gives at most `1 - e^{-t}`. The mean of the sum of the squares of all shares is `χ(t)/N`, which gives the last bound.

**(f)** Let `I` be the infinite region at time `t`, or empty if there is none. This is a stationary random set. By the ergodic theorem it has almost surely a density `η`, along the cubes `B_m = {-m, ..., m}^d`, and `E η = P(0 ∈ I)`. As `η` is invariant, `E η^2 = E[η 1{0 ∈ I}]`, which is the limit of the mean of `P(0 ∈ I, y ∈ I)` over `y ∈ B_m`. If `0` and `y` are both in `I`, they are in the same region at time `t`. This has probability at most `1 - e^{-t}` plus the probability that they are in the same region at time 0. The mean of the latter over `y ∈ B_m` is the mean share of `B_m` that lies in the region of `0` at time 0. This region is finite, so the mean share tends to 0. Hence `P(0 ∈ I)^2 = (E η)^2 ≤ E η^2 ≤ 1 - e^{-t}`. ∎
