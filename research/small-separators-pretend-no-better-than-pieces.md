---
rg: 2
id: small-separators-pretend-no-better-than-pieces
kind: claim
title: "Planar networks, and all families of networks with small separators, cannot pretend to be an infinite homogeneous network at a better exponential rate than pieces cut out of it; in a planar network the share of places that see a d-regular tree up to distance r is (d-1)^(-r), up to a power of r"
distinct_from:
  finite-worlds-fool-nearly-all-or-exponentially-few: "That is about all finite worlds; there free groups have the rate 0, since large graphs without short cycles exist. Here the worlds come from a family that can be cut into small parts, and the rate is found exactly."
  a-local-rule-can-tell-infinite-from-finite: "That defines the rate for all finite networks and reads it as the error of a local rule. Here the finite networks are restricted to a family, for example the planar ones, and the rate has a known positive value."
---

**Setting.** `Y` is an infinite connected graph in which each place has `d` neighbours and whose symmetries carry each place to each other one; edges may have colours and directions, and then the symmetries respect them. `B_r` is the ball of radius `r`, with all edges between its places. In a finite network `X` a place `x` is *deceived up to `r`* if its ball of radius `r` in `X` looks like `B_r`, with `x` in the middle. Let `A_r(X)` be the set of these places.

For a family `W` of finite networks let `a_W(r)` be the supremum of `|A_r(X)|/|X|` over the `X` in `W`. For finite sets `P` of places of `Y` let `int_r P` be the set of the places whose ball of radius `r` lies in `P`, and `a_P(r)` the supremum of `|int_r P|/|P|`: what one reaches with pieces of `Y` itself.

`W` is *hereditary* if with `X` it contains each network that one gets by taking some of the places of `X` and all edges between them. `W` *can be cut into small parts* if for each `eps > 0` there is a `k` such that from each `X` in `W` with at most `d` neighbours at each place one can remove at most `eps |X|` edges such that only parts with at most `k` places are left. (This is called hyperfinite.) Examples with both properties: all planar graphs; the graphs on a fixed surface; each family that is closed under minors and is not the family of all graphs; graphs of bounded tree width.

**Theorem 1 (planar networks, with numbers).** Let `Y` be the tree with `d >= 3` neighbours at each place. In each finite planar graph `X`, for each `r >= 1`,

    |A_r(X)| / |X|  <=  r^(1 + 1/(d-1)) (d-1)^(-(r-1)).

Finite trees reach every share below `(d-1)^(-r)`. So the best share is `(d-1)^(-r)`, up to a factor that is at most `(d-1) r^(1 + 1/(d-1))`.

**Theorem 2 (all homogeneous networks, all such families).** Let `W` be hereditary. Then `a_W(r+t) <= a_W(r) a_W(t)`, so `delta_W = lim - log a_W(r)/r` exists (it may be infinite). If `W` can also be cut into small parts, then

    a_P(r)  >=  e^(-delta_W r)   for all r,      so      delta_W >= delta_P,

where `delta_P = lim - log a_P(r)/r`. More exactly there are only two cases:

- if `a_W(r) > 0` for all `r`, then `W` contains all finite pieces of `Y`, and `delta_W = delta_P`;
- if `a_W(r) = 0` for some `r`, then `delta_W` is infinite.

**Theorem 3 (without cutting every value occurs).** Let `Y` be the tree with `d >= 3` neighbours at each place. For each `c` with `0 <= c <= log(d-1)` there is a hereditary family `W` of finite networks with `delta_W = c`.

So a hereditary family that can be cut into small parts has the rate `log(d-1)` or an infinite one, and nothing else. For all hereditary families together the possible values are exactly the numbers from 0 to `log(d-1)`, and infinity.

**Values.** `delta_P` is known in many cases (`discovery-rate-by-weights-and-by-pieces`). For the tree with `d` neighbours it is `log(d-1)`. For Cayley graphs of free groups, of all hyperbolic groups, and of all groups with rapid decay it is the growth rate `v` of the graph. It is 0 exactly if `Y` is amenable (this means: there are finite sets of places with relatively few neighbours outside). So in planar worlds, for example, at most the share `e^(-(v - o(1)) r)` of the inhabitants can be made to believe up to the radius `r` that they live in a given hyperbolic group. For free groups, and for surface groups with their usual planar networks, this rate is reached; if the network of the group is not planar, then nobody can be made to believe it for large `r`.

**Corollary (a good lie needs networks that cannot be cut).** Let `c < delta_P(Y)`, and let `X_1, X_2, ...` be finite networks in which at least the share `e^(-c r_i)` of the places is deceived up to `r_i`, where `r_i -> infinity`. Then there is an `eps > 0` such that for each `k` some `X_i` contains a network `X'` (some places with all edges between them) with at most `d` neighbours at each place, from which one must remove more than `eps |X'|` edges before only parts with at most `k` places are left.

**In words.** Large finite networks without short cycles look like a tree from every place. So among all finite networks everybody can be fooled. The theorem says that this needs networks that are hard to cut, like expanders. If the network must be drawn in the plane, or can be cut into small parts for another reason, then, up to factors `e^(o(r))`, nothing is better than to cut a piece out of the infinite network and to accept that most places lie near the edge. (For small `r` one can do better: large pieces of the hexagonal grid look like the tree with three neighbours up to `r = 2` from nearly each place.)

**Known before.** That families like the planar graphs can be cut into small parts is due to Lipton and Tarjan and, for minors, to Alon, Seymour and Thomas; the notion goes back to G. Elek (*The combinatorial cost*) and O. Schramm. O. Schramm (*Hyperfinite graph limits*, [arXiv:0711.3808](https://arxiv.org/abs/0711.3808)) and I. Benjamini, O. Schramm and A. Shapira ([arXiv:0801.2797](https://arxiv.org/abs/0801.2797)) show what this means for limits: a limit of such networks can again be cut into small parts. So the share must tend to 0 if `Y` is not amenable. Limits of graphs without a fixed minor are described in [arXiv:2508.06731](https://arxiv.org/abs/2508.06731). Our proof of Theorem 2 is a version with numbers of this circle of ideas; the choice of a good scale is the new step. We found no statement about the rate, and none about the share of tree-like places in planar graphs, in three web searches on 16 December 2026; we read excerpts only. This is not a claim of priority.

**Later.** The power of `r` in Theorem 1 can be replaced by a constant factor, for all minor-closed families except the family of all graphs: `cycles-help-planar-networks-by-a-constant-factor`.

**Not covered.** The random walker in place of the careful explorer; a description of `delta_W` by the price for cutting the networks of `W`.

Proof in `small-separators-pretend-no-better-than-pieces-proof`; for readers from outside in `notes/how-far-from-finite.md`. One independent AI reader checked Theorems 1 and 2 and the corollary step by step, by hand, and a second one Theorem 3; both found the proofs correct ([review](../research-reviews/small-separators-pretend-no-better-than-pieces-proof.md)). No human expert has checked it.
