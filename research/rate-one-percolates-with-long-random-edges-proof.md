---
rg: 2
id: rate-one-percolates-with-long-random-edges-proof
kind: route
title: "Hide the graph and show only the clusters: two clusters with many vertices in a box are then probably adjacent, and Kingman's coalescent does the rest"
target: rate-one-percolates-with-long-random-edges
requires: []
---

Clusters start as single vertices. Two clusters are adjacent if an edge joins them, and any two adjacent clusters merge at rate 1.

## 1. One exact formula, and nonamenable graphs

Let `x, y` be joined by an edge. As long as they lie in different clusters, these clusters are adjacent, so they merge at rate 1. Every event that brings `x` and `y` together is a merger of these two clusters. So, given the graph,

`P(x and y are in different clusters at time t) = e^{-t}`.   (1)

If `x` and `y` are joined by a path and lie in different clusters, then the ends of some edge of the path do, too. So, with the graph distance `dist(x,y)`,

`P(x and y are in different clusters at time t) ≤ dist(x,y) e^{-t}`.   (2)

**Finite graphs.** Let `G` have `N` vertices and degrees at most `D`, and `|∂K| ≥ h|K|` for all sets `K` with `|K| ≤ N/2`, where `∂K` is the set of edges that leave `K`. The sum of `|∂C|` over all clusters counts each edge between different clusters twice. By (1) its mean at time `t` is at most `D N e^{-t}`. If no cluster has more than `N/2` vertices, the sum is at least `hN`. By Markov's inequality this has probability at most `(D/h) e^{-t}`.

**Infinite graphs.** Let `G` be transitive and unimodular with degree `D`, and `|∂K| ≥ h|K|` for all finite `K`. Let `m ≥ 1`, and let two adjacent clusters merge at rate 1 as long as both have at most `m` vertices, and not at all otherwise. In this process rates and ranges are bounded. So it exists, and its law is invariant under the automorphisms. Let `θ_m` be the probability that the cluster of a given vertex has more than `m` vertices at time `t`. If two neighbouring vertices are in different clusters at time `t`, both with at most `m` vertices, then these clusters could merge at rate 1 during the whole time. So this has probability at most `e^{-t}`. Let every vertex `x` whose cluster `C` has at most `m` vertices send the mass `b(x)/|C|` to each vertex of `C`, where `b(x)` is the number of edges from `x` to other clusters. A vertex sends at most `D e^{-t} + D θ_m` on average. It receives `|∂C|/|C| ≥ h` if its cluster has at most `m` vertices. By the mass transport principle `h(1 - θ_m) ≤ D e^{-t} + D θ_m`, so

`θ_m ≥ (h - D e^{-t})/(D + h)` for every `m`.

Now consider a process without the bound `m`, whose law is invariant and in which adjacent finite clusters merge at rate 1. If all clusters were finite at time `t` almost surely, (1) would hold, and the same transport for all vertices would give `h ≤ D e^{-t}`. So for `t > log(D/h)` there is an infinite cluster with positive probability. This proves (c).

## 2. The line for `s > 2`

Let `d = 1` and `s > 2`. Call the edge `{i, i+1}` a *bridge* if no other edge joins `(-∞, i]` to `[i+1, ∞)`. There are `r` pairs `x ≤ i < y` with `y - x = r`. So an edge is a bridge with probability `exp(-β Σ_{r≥2} r^{1-s}) > 0`. The two clusters at the ends of a bridge are joined by this edge only, as long as they are different. So we may let them merge when an exponential clock of the bridge itself rings, with independent clocks for all bridges. The graph is ergodic under translations. So for every `t` there are almost surely infinitely many bridges on both sides of 0 whose clocks have not rung up to time `t`. They cut the line into finite pieces that do not influence each other up to time `t`. So the process is well defined, and all clusters are finite at every time. This proves (b).

## 3. Hidden edges

Let `V` be a finite set. For each pair `{x,y}` let `0 ≤ w_{xy} ≤ ∞`, and let the edge `xy` be present with probability `1 - e^{-w_{xy}}`, independently. Given the graph, the process runs as above. Let `H_t` be the history of the *partition* up to time `t`: which clusters merged, and when. It does not contain the graph. For disjoint `A, B` let `W(A,B)` be the sum of `w_{xy}` over `x ∈ A`, `y ∈ B`.

**Lemma 1.** Let `A ≠ B` be clusters at time `t`. Then `P(A and B are not adjacent | H_t) ≤ exp(-e^{-t} W(A,B))`.

*Proof.* Given the graph, the density of a history up to time `t` is

`∏ 1{the two clusters that merge are adjacent} · exp( - ∫_0^t (number of adjacent pairs of clusters at time u) du )`,

with one factor for every merger. Consider the edges between `A` and `B`. No factor of the product depends on them, because the two clusters of each merger so far lie in the same cluster at time `t`. In the exponent they occur only in the pairs of clusters `A' ⊂ A`, `B' ⊂ B` at time `u`. Let `η` be the set of edges between `A` and `B`, and `N_η(u)` the number of such pairs that are joined by an edge of `η`. Given `H_t`, the law of `η` is therefore its original law, weighted with `exp(-∫_0^t N_η(u) du)`. Since `N_η(u) ≤ |η|`, this weight is at least `e^{-t|η|}`, and it is 1 for `η = ∅`. So

`P(η = ∅ | H_t) ≤ P(η = ∅) / E[e^{-t|η|}] = ∏ e^{-w} / ( e^{-w} + (1 - e^{-w}) e^{-t} ) = ∏ 1 / ( 1 - e^{-t} + e^{-t} e^{w} )`,

with the product over all `w = w_{xy}`, `x ∈ A`, `y ∈ B`. The exponential function is convex, so `1 - e^{-t} + e^{-t} e^{w} ≥ exp(e^{-t} w)`. ∎

So with respect to the history of the partition alone, two clusters `A, B` merge at the intensity `P(A, B adjacent | H_t) ≥ 1 - exp(-e^{-t} W(A,B))`.

**Lemma 2.** Let `Q ⊂ V`, `T > 0`, and `t < t + δ ≤ T`. Suppose `M > 0` is such that `e^{-T} W(A,B) ≥ log 2` for any two disjoint sets `A, B` with at least `M` elements in `Q` each. Let `S` be the set of vertices of `Q` whose cluster at time `t` has at least `M` elements in `Q`. Then for every integer `z ≥ 1`, with probability at least `1 - 4/(zδ)`, the set `S` is covered by at most `z` clusters at time `t + δ`. This holds conditionally on `H_t`.

*Proof.* Let `Z_u` be the number of clusters at time `u ≥ t` that contain a vertex of `S`. Each of them contains a cluster of time `t` with at least `M` elements in `Q`. So any two of them merge at intensity at least `1/2`. So `Z` falls by at least 1 at intensity at least `Z(Z-1)/4`, whatever the other clusters do. Let `f(j) = Σ_{z<i≤j} 4/(i(i-1)) ≤ 4/z`, and let `τ` be the time from `t` until `Z ≤ z`. The process `f(Z_u) + u`, stopped at the time `t + min(τ,δ)`, is a supermartingale. So `min(τ,δ)` has mean at most `4/z`, and Markov's inequality gives `P(τ > δ) ≤ 4/(zδ)`. ∎

## 4. Short paths

From now on `d < s < 2d`, `V` is the torus `(Z/nZ)^d`, `|x-y|` is its distance in the maximum norm, `w_{xy} = ∞` for nearest neighbours, and `w_{xy} = β|x-y|^{-s}` for all other pairs.

**Lemma 3.** For every `κ > 0` there is a function `q` with `q(ℓ) → 0` as `ℓ → ∞`, which depends only on `d, s, β, κ`, such that for all `n ≥ 2ℓ` and all `x, y` in a cube of side `ℓ`: `P(dist(x,y) > ℓ^κ) ≤ q(ℓ)`.

*Proof.* Fix `a` with `s/2d < a < 1`. We show by induction on `j`: there are `C_j` and `q_j(ℓ) → 0` such that for `x, y` in a cube `Q` of side `ℓ`, with probability at least `1 - q_j(ℓ)`, there is a path from `x` to `y` inside `Q` with at most `C_j ℓ^{a^j}` edges. For `j = 0` nearest-neighbour edges suffice, with `C_0 = d` and `q_0 = 0`.

Suppose this holds for `j`. Let `m = ⌈ℓ^a⌉`, and let `ℓ` be so large that `ℓ > 8m`. First let `|x-y| ≥ 2m`. Then there are disjoint cubes `Q_x, Q_y ⊂ Q` of side `m` with `x ∈ Q_x`, `y ∈ Q_y`. There are `m^{2d}` pairs `(u,v) ∈ Q_x × Q_y`, all with distance at most `ℓ`. So no edge joins `Q_x` to `Q_y` with probability at most `exp(-β m^{2d} ℓ^{-s}) ≤ exp(-β ℓ^{2da-s})`, which tends to 0. If there are such edges, take the first one, `{u,v}`, in a fixed order. It is independent of the edges inside `Q_x` and inside `Q_y`. So we can apply the assumption to `x, u` in `Q_x` and to `v, y` in `Q_y`, and get a path with at most `2C_j m^{a^j} + 1` edges. If `|x-y| < 2m`, there is a `z ∈ Q` with `|x-z| ≥ 2m` and `|y-z| ≥ 2m`, because `ℓ > 8m`; we connect `x` to `z` and `z` to `y`. This gives the statement for `j+1`.

Finally choose `j` with `a^j < κ`. ∎

## 5. The giant cluster

Let `0 < ε < 1`. We may assume that `ε` is a power of `1/2`.

**Scales.** Let `γ = d - s/2 > 0`, `b = 1/2 + d/s > 1`, `κ = γ/4`. Then `2d - s = 2γ` and `2d - sb = γ`. For a number `ℓ_0` that is chosen below, let `ℓ_{k+1} = ⌊ℓ_k^b⌋`,

`δ_k = 2^{-k-1}`, `ε_k = 2^{-k-4} ε^2`, `z_k = 4/(δ_k ε_k)`, `M_0 = ℓ_0^d/2`, `M_{k+1} = ε_k ℓ_k^d / z_k = 2^{-3k-11} ε^4 ℓ_k^d`,

`t_0 = 2κ log ℓ_0`, `t_{k+1} = t_k + δ_k`, `T = t_0 + 1 + 8/ε`. So `z_k` is an integer, `t_k < t_0 + 1` for all `k`, and `e^{-T} = c ℓ_0^{-γ/2}` with `c = e^{-1-8/ε}`. If `ℓ_0` is large enough, depending on `d, s, β, ε`, then `ℓ_k` increases doubly exponentially, and for all `k ≥ 0`

`e^{-T} β M_k^2 (2ℓ_k)^{-s} ≥ log 2`.   (3)

For `k = 0` the left side is `c β 2^{-2-s} ℓ_0^{2γ - γ/2}`. For `k+1` it is at least `c ℓ_0^{-γ/2} β 2^{-6k-22} ε^8 ℓ_k^{2d} 2^{-2d} ℓ_k^{-sb} ≥ c β ε^8 2^{-6k-22-2d} ℓ_k^{γ/2}`.

**Boxes.** Let `n ≥ 4ℓ_0`, and let `K` be the largest number with `ℓ_K ≤ n`. An interval of length at least `ℓ` can be cut into intervals with lengths in `[ℓ, 2ℓ)`. So we can cut the circle `Z/nZ` into intervals of level `K` with lengths in `[ℓ_K, 2ℓ_K)`, these into intervals of level `K-1`, and so on. Products of `d` intervals of level `k` are the *boxes of level `k`*. Each box of level `k` is contained in one of level `k+1`. The torus itself is the only box of level `K+1`. Two vertices of a box of level `k ≤ K+1` have distance less than `2ℓ_k`. (For `K+1` this holds because `n < ℓ_{K+1}`.) So by (3) the assumption of Lemma 2 holds for every box `Q` of level `k` with `M = M_k`.

A vertex is *`k`-heavy* at time `t` if its cluster has at least `M_k` elements in its box of level `k`. Let `u_k` be the mean share of the vertices of the torus that are not `k`-heavy at time `t_k`.

**The start: `u_0 ≤ ε^2/4`, if `ℓ_0` is large.** Let `Q` be a box of level 0. Any two of its vertices lie in a cube of side `2ℓ_0`. By (2) and Lemma 3 they are in different clusters at time `t_0` with probability at most `ρ = q(2ℓ_0) + (2ℓ_0)^κ ℓ_0^{-2κ}`, and `ρ → 0` as `ℓ_0 → ∞`. So the mean number of ordered pairs in `Q` that are separated is at most `ρ|Q|^2`. A vertex whose cluster has fewer than `|Q|/2` elements in `Q` is separated from more than `|Q|/2` vertices of `Q`. So the mean number of such vertices is at most `2ρ|Q|`. All others are 0-heavy, because `|Q|/2 ≥ M_0`.

**The step: `u_{k+1} ≤ u_k + 2ε_k` for `0 ≤ k ≤ K`.** Let `Q` be a box of level `k`, and `S` the set of its vertices that are `k`-heavy at time `t_k`. By Lemma 2, with probability at least `1 - ε_k`, at most `z_k` clusters cover `S` at time `t_{k+1}`. In this case those of them with fewer than `M_{k+1}` elements in `Q` contain together at most `z_k M_{k+1} = ε_k ℓ_k^d ≤ ε_k |Q|` vertices of `S`. All other vertices of `S` are `(k+1)`-heavy, because `Q` is contained in a box of level `k+1`. So in `Q` the mean number of vertices that are `k`-heavy at time `t_k` and not `(k+1)`-heavy at time `t_{k+1}` is at most `2ε_k|Q|`.

Together `u_k ≤ ε^2/4 + Σ 2ε_j ≤ ε^2/2` for all `k ≤ K+1`.

**One cluster.** Let `S` be the set of the vertices that are `(K+1)`-heavy at time `t_{K+1} ≤ t_0 + 1`. By Markov's inequality `|S| ≥ (1-ε) n^d` with probability at least `1 - ε/2`. We apply Lemma 2 to the whole torus with `M = M_{K+1}`, from time `t_{K+1}` to time `t_{K+1} + 8/ε ≤ T`, with `z = 1`. With probability at least `1 - ε/2` one cluster covers `S`. So with probability at least `1 - ε` one cluster has at least `(1-ε) n^d` vertices at time `T`. As the process on the torus is invariant under translations, a given vertex lies in it with probability at least `(1-ε)^2`. This proves (a). ∎

## 6. What would be enough with nearest-neighbour edges only

The following lemma holds on every finite graph, and on infinite graphs for every process in which two adjacent clusters merge at rate 1 whenever at least one of them is finite. It says how many neighbours are enough for large clusters to appear in bounded time.

Let `φ` be positive and nondecreasing with `Σ_k 1/φ(2^k) < ∞`, for example `φ(m) = (1 + log m)^2`. A cluster `C` with `2^k ≤ |C| < 2^{k+1}` is called *poor* if it has fewer than `φ(2^k)` neighbours with at least `2^k` vertices, and *rich* otherwise.

**Lemma 4.** Let `C_u` be the cluster of a given vertex at time `u`. For all `0 ≤ t_0 < T` and `0 ≤ k_0 < m`

`P(|C_T| < 2^m) ≤ P(|C_{t_0}| < 2^{k_0}) + (1/(T - t_0)) ( Σ_{k ≥ k_0} 1/φ(2^k) + ∫_{t_0}^T P(C_u is poor and 2^{k_0} ≤ |C_u| < 2^m) du )`.

*Proof.* For `k_0 ≤ k < m` let `τ_k` be the time in `[t_0, T]` during which `2^k ≤ |C_u| < 2^{k+1}` and `C_u` is rich. During this time `C_u` merges with a cluster of at least `2^k` vertices at rate at least `φ(2^k)`, and then it has at least `2^{k+1}` vertices. So `τ_k` has mean at most `1/φ(2^k)`. Let `π` be the time in `[t_0, T]` during which `C_u` is poor and `2^{k_0} ≤ |C_u| < 2^m`. If `|C_{t_0}| ≥ 2^{k_0}` and `|C_T| < 2^m`, then `π + Σ τ_k = T - t_0`. Markov's inequality for `π + Σ τ_k` gives the claim. ∎

On a transitive graph the probability in the integral is the share of the vertices that lie in poor clusters. So the following is enough for clusters of any size to appear in bounded time: for some `φ`, `δ > 0`, `k_0` and `t_0 < T` the right side is at most `1 - δ` for all `m`. The sum over `k` is divided by `T - t_0`. So **it is enough that the share of the vertices in poor clusters, averaged over a long time, stays below 1 by a fixed amount.** In `Z^3` the first term is small for large `t_0`: by (1) and mass transport `|∂C|/|C|` has mean at most `6e^{-t_0}`, so most vertices are in large clusters.

**In the plane almost all large clusters are poor.** The clusters with at least `2^k` vertices form a planar graph. So their mean number of neighbours among each other is at most 6, and at most the share `6/φ(2^k)` of them has `φ(2^k)` or more such neighbours. A rich cluster with `2^k ≤ |C| < 2^{k+1}` is one of these and has fewer than `2^{k+1}` vertices. So the number of vertices in rich clusters with at least `2^{k_0}` vertices is at most

`Σ_{k ≥ k_0} 2^{k+1} (6/φ(2^k)) #{C : |C| ≥ 2^k} ≤ (6/φ(2^{k_0})) Σ_C Σ_{k : 2^k ≤ |C|} 2^{k+1} ≤ (24/φ(2^{k_0})) Σ_C |C|`.

So on a finite planar graph, and in the same way for densities in `Z^2`, at most the share `24/φ(2^{k_0})` of all vertices lies in rich clusters with at least `2^{k_0}` vertices, at every time.

The lemma in this form and the calculation for the plane are due to the reviewer. The author had a weaker version.

## 7. Remarks

* **The graph is amenable.** As `n → ∞` it converges to a random graph on `Z^d`, which is locally finite because `s > d`. The mean number of edges that leave a box of side `ℓ` is of smaller order than `ℓ^d`, also because `s > d`.
* **Where `s < 2d` is used:** in `γ > 0`. Two clusters with almost all the vertices of two boxes of side `ℓ` at distance about `ℓ` are joined by about `ℓ^{2d-s}` edges.
* **The time.** `T` depends on `β`, `s`, `d` and `ε` through `ℓ_0`. We have made no attempt to find a good value.
