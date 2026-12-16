---
rg: 2
id: expanding-pieces-close-up-with-labels-proof
kind: route
title: Reroute the missing edges through far apart edges of the same label, each inside a correct ball
target: expanding-pieces-close-up-with-labels
requires: []
---

**Step 0. At least two edges leave every finite nonempty set `A` of vertices of the Cayley graph `Gamma` of `P`.** `Gamma` has an edge from `g` to `sg`, labelled `s`, for each `g` in `P` and `s` in `S`. Left multiplication by `s` is a bijection of `P` and `A` is finite, so as many points of `A` are sent out of `A` by `s` as points outside `A` are sent into it. So the number of edges with label `s` that leave `A` is even, for every `s`. As `Gamma` is connected and infinite, the total number is not `0`.

**Step 1. Choice of edges.** Let `D = 2|S|`, a bound for the degrees, let `r` be an integer with `r >= 8/gamma`, and `R = r + 2`. For `s` in `S` let

`O_s = {x in V_0 : sigma(s)x not in V_0}`,  `I_s = {y in V_0 : sigma(s)^(-1)y not in V_0}`.

These sets have the same size `k_s`, since `sigma(s)` is a permutation of `V` and `V_0` is finite. The sum over `s` of `2 k_s` is `|dV_0|`. Let `B` be the union of all `O_s` and `I_s`, so `|B| <= |dV_0| <= alpha |V_0|`.

We choose, for each `s`, `k_s` edges with label `s`, `e = (x, sigma(s)x)`, such that `x` is an `R`-good vertex of `V_0`, no vertex at distance at most `r` from an end of `e` is in `B`, and the ends of different chosen edges have distance greater than `2r`. This is possible, one edge after the other, if `alpha` is small. The vertices `x` that are not allowed are the at most `alpha |V_0|` that are not `R`-good, those at distance at most `r+1` from `B`, at most `alpha |V_0| (D+1)^(r+1)`, and those at distance at most `2r+2` from an
end of a chosen edge, at most `2 alpha |V_0| (D+1)^(2r+2)`. For small `alpha`, depending on `D` and `r`, the sum is less than `|V_0|`. (If `alpha |V_0| < 1`, then `dV_0` is empty and nothing has to be chosen.)

For a chosen edge `e` let `B_e` be the set of vertices at distance at most `r` from an end of `e`. A path from `e` that leaves `V_0` passes through `B` before it leaves. So `B_e` is contained in `V_0`. It contains no end of another chosen edge, the sets `B_e` are pairwise disjoint, and `B_e` lies in the `(r+1)`-ball around `x`, which with all edges that meet `B_e` is isomorphic to the corresponding part of `Gamma`, as `x` is `(r+2)`-good. In particular `e` is not a loop.

**Step 2. The new permutations.** Fix `s`. Pair the `k_s` chosen edges `(x_i, y_i)` with label `s`, `y_i = sigma(s)x_i`, with the elements `o_i` of `O_s` and `i_i` of `I_s`. Put `tau(s)o_i = y_i`, `tau(s)x_i = i_i`, and `tau(s)x = sigma(s)x` for all other `x` in `V_0`. Each `x_i` is outside `B`, so it is not in `O_s`, and `tau(s)` is well defined. It is a permutation of `V_0`: the values `sigma(s)x` for `x` outside `O_s` are the elements of `V_0` outside `I_s`; the values `y_i` are taken over by the `o_i`,
and the `x_i` get the values in `I_s`. The number of changes is `2 k_s`, and the sum over `s` is `|dV_0|`.

So the graph `G'` of `tau` arises from the graph of `V_0` in `V` by deleting the chosen edges and adding `o_i y_i` and `x_i i_i`.

**Step 3. Expansion.** Let `T` be a subset of `V_0` with `|T| <= |V_0|/2`. Let `M` be the set of ends of the chosen edges and `b(T)` the number of edges from `T` to the complement of `V_0`.

*(a)* `|d_tau T| >= |dT| - 2|T cap M|`. The edges in `dT` that are not in `G'` are the `b(T)` edges that leave `V_0` and chosen edges with exactly one end in `T`, at most `|T cap M|`. On the other hand, each of the `b(T)` edges corresponds to an `o_i` or an `i_i` in `T` for its label, hence to a new edge from this vertex to a point of `M`. This correspondence is a bijection between the edges that leave `V_0` and the new edges, and also between the new edges and `M`, because the chosen edges have no common ends. At most `|T cap M|` of these new edges have
their end in `M` inside `T`. So at least `b(T) - |T cap M|` new edges are in `d_tau T`.

*(b)* `|d_tau T| >= |T cap M|/2 - |T|/r`. Let `e` be a chosen edge with an end `x` in `T`. If `T cap B_e` has at least `r` elements, call `e` large; as the `B_e` are disjoint, there are at most `|T|/r` large edges. Let `e` be not large and let `A` be the set of vertices that can be reached from `x` by paths inside `T cap B_e` that do not use `e`. As `|A| < r`, all points of `A` have distance less than `r` from `x`, so all their neighbours are in `B_e`. By Step 0 and the isomorphism of Step 1, some edge `f != e` leaves `A`. Its other end is in
`B_e`, and not in `T` by the choice of `A`. The edge `f` is not a chosen edge, because `B_e` contains no end of another chosen edge, and both ends of `f` are in `V_0`. So `f` is an edge of `G'` and is in `d_tau T`. Different `e` give different `f`, because the `B_e` are disjoint. The number of chosen edges with an end in `T` is at least `|T cap M|/2`.

By (a), (b) and the hypothesis,

`|d_tau T| >= gamma |T| - 2|T cap M| >= gamma |T| - 4 |d_tau T| - 4|T|/r`,

so `5 |d_tau T| >= (gamma - 4/r)|T| >= (gamma/2)|T|`. QED
