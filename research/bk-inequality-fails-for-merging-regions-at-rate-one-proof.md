---
rg: 2
id: bk-inequality-fails-for-merging-regions-at-rate-one-proof
kind: route
title: "Two outside regions that merge early take fewer vertices away from both sides: many witnesses, or a tree close to its critical time, turn this one merger into a common cause"
target: bk-inequality-fails-for-merging-regions-at-rate-one
requires: []
---

Any two adjacent regions merge at rate 1. The clock of a pair of regions has no memory. So we may choose at any time, looking at the past, which random variable drives it.

**Notation.** In all graphs below two *outside* vertices are joined to each other. `σ` is the time at which they merge. It is exponential with rate 1, whatever else happens. A region is *free* if it holds no outside vertex. `Λ(q) = 2q` for `q ≤ σ` and `Λ(q) = σ + q` after: this is the integral of the number of outside regions. `p(r) = 1 - e^{-r}`, and

`J(r,σ) = ∫_0^r e^{-q-Λ(q)} dq = r - r^2 - σr + σ^2/2 + O(r^3)` for `σ ≤ r`.

`J` grows with `r`. It falls with `σ` for `σ < r` and is constant for `σ ≥ r`.

# Part (a): sizes

**1. Graph.** The outside vertices `h_1, h_2` are joined to all other vertices. `a` has `n` leaves, `b` has `n` leaves, and there are no other edges.

*Increasing families first.* `𝒰`: "`C(a)` holds `h_1` or `h_2`, or at least `k` leaves of `a`". `𝒱`: the same for `b`. Every free region is adjacent to every outside region. So, given `σ`:

* the side of `a` and the side of `b` are independent;
* `C(a)` is free at time `t` with probability `e^{-Λ(t)}`;
* given this, each leaf of `a` lies in `C(a)` independently with probability `J(t,σ)`, since it must meet `a` before an outside region takes it.

Let `S(σ)` be the conditional probability that `𝒰` fails. If `a ~ b`, then `𝒰` and `𝒱` both happen, because the two regions can meet only through `h_1, h_2`. So *exactly*

`P(𝒰, 𝒱, C(a) ≠ C(b)) - P(𝒰)P(𝒱) = Var S(σ) - P(a ~ b)`.

Let `k/n` tend to a number just above `J(t,t)`, and `n → ∞`. By the law of large numbers `S → e^{-2t}` for `σ > t`, and `S → 0` for `σ < t`, except for `σ` close to `t`. With `y = e^{-t}` the variance comes as close as we like to `y^4 · y(1-y) ≥ t - 5.5t^2`, and `P(𝒰) = P(𝒱)` to `1 - y^3 ≤ 3t`. Always `P(a ~ b) ≤ (1-y^2)^2 ≤ 4t^2`, since both regions must be taken. So for `t ≤ 1/10` and suitable `n, k` the left side of (BK), divided by the right side, is at least about

`1 + (t - 9.5t^2)/(9t^2) = 1/(9t) - 1/18 > 1/(10t)`.

All these inequalities are strict in the limit, so they hold for large finite `n`.

*Sizes.* Take `m = k + 1`. If `C(a)` is free, it has at least `m` vertices exactly if it holds at least `k` leaves. If `C(a)` holds `h_i`, it has at least `m` vertices with probability tending to 1: given the history of `h_1, h_2, a, b`, the `2n` leaves are independent, and each is taken by at most three regions at rate 1 each. So each lies in the region of `h_i` with probability at least `∫_0^t e^{-3q} dq = J(t,t)`. These are at least about `2nJ(t,t)` leaves, and `k` is just above `nJ(t,t)`. So all probabilities change only by `o(1)`. ∎

*Example with numbers.* For `e^{-t} = 19/20`, `n = 10^9`, `k = 47757666` a calculation with rational numbers and Hoeffding's inequality gives a factor of at least 1.52 for `𝒰, 𝒱` (`sizes-exact-certificate.py`).

*Remark.* With `K` outside vertices in place of two, first `n → ∞` for each `K` and then `K → ∞`, at the time at which they are all still apart with probability `1/2`, the left side tends to `1/2` and the right side to `1/4` for suitable sizes, because `a` and `b` are then still free with probability `1 - O(1/K)`; this is the largest difference possible, as the left side is at most the smaller of the two factors.

# Part (b): pairs

**Graph.** The outside vertices are `z_1, z_2`. A tree has the root `a`; `a` has `K` children, every other inner vertex has `d` children, and all leaves have level `ℓ`. All leaves are joined to `x`. All tree vertices of a level greater than `ℓ_0`, the *exposed* ones, are joined to `z_1` and `z_2`. A second copy of the tree and of `x`, with root `b` and end `y`, uses the same `z_1, z_2`.

For large `d` let `t` be the solution of `d J(t, t/2) = 1` near `1/d`. Let `K = ⌈t^{-3}⌉` and `ℓ_0 = ⌈10 t^{-1} log(1/t)⌉`, and let `ℓ` be large, depending on `t`. A *piece* is a free region without `x`; on the side of `a` it is a connected part of the tree and has a top vertex.

*Given `σ`, the two sides are independent.* A free region lies on one side, and its neighbours lie on this side or are outside regions. So every clock except that of `z_1, z_2` belongs to one side.

Let `A(r)` be the event that at some time up to `r` the regions of `a` and `x` were free, and adjacent or equal.

**2. `A(r)` is likely if `σ` is small.** Each tree vertex `v ≠ a` gets an exponential variable `τ_v` of rate 1. It drives the clock between the piece with top `v` and the piece of its parent. Each tree vertex `v` also gets a time `η_v` with hazard `Λ'`, the first ring of the clocks between the piece with top `v` and all outside regions. A ring has an effect only if the two touch. So before `η_v` this piece does not merge with an outside region. For the free region of `x` we use such a time `η_x`. Given `σ`, all these variables are independent. Call `v` *good* if `τ_v ≤ r` and `τ_v < η_v`. The probability of this is `J(r,σ)`.

*If `η_a, η_x > r`, and if all vertices `v_1, …, v_ℓ` of a path from `a` to a leaf are good, then `A(r)` happens.* Suppose not. Then at time `r` the regions of `a` and `x` are free, different and not adjacent. If `v_ℓ` were in `C(a)`, they would be adjacent. So let `v_j` be the first vertex of the path outside `C(a)`, and look at the regions of `v_{j-1}` and `v_j` just before the time `τ = τ_{v_j}`.

* The region of `v_{j-1}` is part of `C(a)` at time `r`. So it is a piece.
* The region of `v_j` does not hold `x`. Otherwise `v_j ∈ C(x)` at time `r`, and `C(a)` and `C(x)` would be adjacent.
* The region of `v_j` is free. As long as it is a piece, its top is `v_j`, and `η_{v_j} > τ`.

So both are pieces, joined by exactly one edge, and they merge at time `τ`. Then `v_j ∈ C(a)`, a contradiction.

Let `μ = d J(r,σ) > 1`. A branching process whose numbers of children are binomial with parameters `d` and `J(r,σ)` survives with a probability `θ ≥ 2(μ-1)/μ^2`. So a good path exists with probability at least `1 - (1 - Jθ)^K`. Take `σ ≤ t/4` and `r = t - t^2/10`. Then `J(r,σ) ≥ t - 1.319 t^2 + O(t^3)` and `1/d = J(t,t/2) = t - 1.375 t^2 + O(t^3)`. So `μ ≥ 1 + t/20`, `θ ≥ t/11`, and `K J θ → ∞` for `t → 0`. After time `r` the clock of `C(a), C(x)` rings before `t` with probability `1 - e^{-t^2/10}`, and `η_a, η_x > t` has probability at least `e^{-4t}`. So for small `t` and `σ ≤ t/4`

`P(a ~ x at time t, in a free region | σ) ≥ t^2/11`.

The same holds for `b, y`, independently, and free regions on different sides are different. So the left side of (BK) is at least `(1 - e^{-t/4}) (t^2/11)^2 ≥ t^5/500`.

**3. Free connections are rare if `σ > t/2`.** At each merger we *record* one edge between the two regions; if both are outside regions, we record `z_1z_2`. The recorded edges inside a region form a spanning tree of it. Suppose `A(r)` happens. Look at the first time at which `C(a)` and `C(x)` are free and adjacent, through an edge from `u ∈ C(a)` to `u' ∈ C(x)`. Here `u' = x`, or `u'` is a child of `u`, since `C(a)` holds all vertices above `u`. The recorded path from `u'` to `x` cannot pass through `u`, so it runs down to a leaf and then to `x`. So there is a path `a = v_0, v_1, …, v_ℓ, v_{ℓ+1} = x` on which all edges `e_j = v_{j-1}v_j` except one, `e_i`, are recorded.

*Product bound.* Fix `σ`, the path and `i`. At an earlier time let some of the edges `e_j`, `j ≠ i`, be still missing. They and `e_i` cut the path into parts, and all parts lie in different regions:

* Two parts on the same side of `e_i`: if they lay in one region, a recorded path would join them, and the edges of our path between them could not all be recorded later.
* Two parts on different sides of `e_i`: up to the first contact the upper parts end in `C(a)` and the lower ones in `C(x)`, and these are different regions.

So each missing `e_j` has its own clock, and is recorded at rate at most 1. It also has its own part: the part with top `v_j` if `j < i`, and the part with bottom `v_{j-1}` if `j > i`. This part must not be taken by an outside region before `e_j` is recorded. If the named vertex is exposed, the rate of this is `Λ'`, and different parts are taken by different clocks. Let `g_j(q)` be the chance that a clock of rate 1 rings between `q` and `r`, and before the part is taken. Then `g_j' = (1 + Λ')g_j - 1` for exposed parts, and `g_j' = g_j - 1` as a bound for the others. The product of the `g_j(q)` over the missing edges, set to 0 when a part is taken, is a supermartingale. So all `e_j`, `j ≠ i`, are recorded in this way up to `r` with probability at most `∏ g_j(0)`. Here `g_j(0) = J(r,σ)` for exposed parts and `p(r)` for the others, and exactly `ℓ_0` of the `ℓ` named vertices are not exposed.

There are `K d^{ℓ-1}` paths and `ℓ+1` choices of `i`, so

`P(A(r) | σ) ≤ (ℓ+1) K d^{ℓ-1} p(r)^{ℓ_0} J(r,σ)^{ℓ-ℓ_0}`.

For `ℓ → ∞` this tends to 0 if `d J(r,σ) < 1`. Let `T(σ)` be the time `r` with `d J(r,σ) = 1`. If `σ > t/2`, then `T(σ) > t`. If `σ ≤ t/2`, then `T(σ) ≥ T(0) = t - (3/8)t^2 + O(t^3)`. Once `C(a)` and `C(x)` are adjacent, they merge at rate 1. So for fixed `t`, by dominated convergence over `σ`, for large `ℓ`

`P(a ~ x, merged while both were free) ≤ (t/2)((3/8)t^2 + O(t^3)) + t^4 = (3/16)t^3 + O(t^4)`.

**4. Connections through `z_1, z_2` are rare.** Suppose `a ~ x` at time `t`, but the two regions did not merge while both were free. One merger cannot join both free regions to an outside region. So this happened to them at two *different* times `s_a, s_x ≤ t`, each at rate at most 2.

Before `s_a` the region `C(a)` must touch an outside region. Either a vertex of `C(a)` is itself exposed, or `C(a)` touches a tree vertex of the outside region. In the second case follow the recorded path from this vertex to a `z`. As in 3, it runs down the tree, at least until the level is greater than `ℓ_0`, because the vertices before touch neither a `z` nor `x`. So on some path from `a` to level `ℓ_0` at most one edge is not recorded. The product bound of 3 holds here with all factors `p`: the upper parts end in `C(a)`, the lower ones in the outside region, and an edge between two outside regions is never recorded. Let `s_0 = t - 3t^2`. The probability that `C(a)` touches an outside region up to `s_0` is at most

`K d^{ℓ_0-1} (p(s_0)^{ℓ_0} + ℓ_0 p(s_0)^{ℓ_0-1}) ≤ K (ℓ_0+1) (d p(s_0))^{ℓ_0-1} ≤ t^5`

for small `t`, because `d p(s_0) ≤ (1-3t)/(1-1.375t-O(t^2)) ≤ 1-t` and `(1-t)^{ℓ_0} ≤ t^{10}`. Otherwise `s_a > s_0`, and

`P(s_0 < s_a ≤ t, s_x ≤ t, s_a ≠ s_x) ≤ ∫_{s_0}^t 2 P(s_x < q) dq + ∫_{s_0}^t 2 P(s_0 < s_a < q) dq ≤ 3t^2 · 4t + O(t^4)`.

With 3, `P(a ~ x) ≤ (12 + 3/16)t^3 + O(t^4) ≤ 12.2 t^3` for small `t` and large `ℓ`. By symmetry `P(b ~ y)` is the same. ∎

# Part (c): three pairs

**5.** Add a vertex `w` joined to `z_1`, and a vertex `w'` joined only to `w`. As long as `C(w)` is free, it touches only the region of `z_1`, and the clocks of `C(w)` are independent of everything in 2. So `P(w ~ w') = 1 - e^{-t}`, and with probability `(1-e^{-t}) e^{-t}` this happens in a free region. Hence the left side is at least `(t^5/500)(1-e^{-t})e^{-t}`, and the right side at most `(12.2 t^3)^2 (1-e^{-t})`. ∎

# Checks

* The constants `1.375`, `1.319`, `3/8` and the bounds for `μ`, `θ` and `d p(s_0)` were compared with a calculation with 60 digits for `t = 10^{-3}, 10^{-5}, 10^{-7}`.
* `pairs-tree-check.cpp` simulates the whole process on 9 small trees with up to 172 vertices, 20,000 runs each. The bounds of 2, 3 and 4 for `A(r)` and for the first contact hold. Most of the upper bounds are above 1 there, so they are hardly tested.
* `pairs-with-a-common-cause.py` puts values for `d, K, ℓ_0, ℓ, t` into the bounds of (b), with 50 digits. For `d = 10^4`, `t = 1/d + 1.49/d^2`, `K = 10^11`, `ℓ_0 = 10^6`, `ℓ = 10^10` the left side is at least `4.37 · 10^{-22}` and the right side at most `4.90 · 10^{-23}`. This is not a simulation. One other AI agent has read the program, and nobody else has run it.
