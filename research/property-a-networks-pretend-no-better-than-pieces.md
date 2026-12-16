---
rg: 2
id: property-a-networks-pretend-no-better-than-pieces
kind: claim
title: "If finite networks of bounded degree have property A together, then the share of their places that see an infinite homogeneous network Y up to distance r falls at least as fast as for pieces of Y; so an exponentially small share of tree-like places already excludes property A"
distinct_from:
  small-separators-pretend-no-better-than-pieces: "That is about hereditary families that can be cut into small parts. Here the condition is property A of G. Yu, a notion of coarse geometry, and the family need not be hereditary; the proof is a reduction to that theorem."
---

**Setting.** `Y` is an infinite connected graph with `d` neighbours at each place, whose symmetries carry each place to each other one. In a finite network `X` a place is *deceived up to `r`* if its ball of radius `r` looks like the ball of radius `r` in `Y`. Let `s_X(r)` be the share of these places. `delta_P(Y)` is the rate for pieces of `Y`: the best share with finite sets `P` of places of `Y` (those places count whose ball of radius `r` lies in `P`) is `e^(-delta_P r + o(r))`. For the tree `delta_P = log(d-1)`; for Cayley graphs of hyperbolic groups it is the growth rate `v`; it is positive exactly if `Y` is not amenable (see `small-separators-pretend-no-better-than-pieces`).

*Property A* of G. Yu is a weak form of amenability for metric spaces. For a sequence of finite networks `X_1, X_2, ...` we mean property A of their coarse disjoint union: one space that contains all of them, with distances between different ones that tend to infinity. If the networks are bounded in degree, it says that they have property A with the same bounds for all.

**Theorem.** Let `X_1, X_2, ...` be finite connected networks with at most `D` neighbours at each place that have property A together. Then for each `c < delta_P(Y)` there is an `r_0` such that for all `r >= r_0` and all `i`

    s_(X_i)(r)  <  e^(-c r).

**Corollary.** Let `c < delta_P(Y)`, and let `X_1, X_2, ...` be finite connected networks of bounded degree with `s_(X_i)(r_i) >= e^(-c r_i)`, where `r_i -> infinity`. Then they do not have property A together. A finitely generated group whose Cayley graph contains a coarsely embedded copy of their coarse disjoint union is not exact.

**The bound is sharp for trees and for all hyperbolic groups.** Finite trees with at most `d >= 3` neighbours at each place have property A together, and for each `r` some of them reach every share below `(d-1)^(-r)`. If `Y` is a Cayley graph of a hyperbolic group with growth rate `v > 0`, then the balls of `Y` have property A together, and they reach the share `C^(-1) e^(-v r)` for some fixed `C`. So for `c > delta_P(Y)` the corollary is false in these cases: the border is exactly the growth rate.

**In words.** It is known that finite `d`-regular networks (`d >= 3`) whose shortest cycles become arbitrarily long do not have property A together (R. Willett), and that the finite quotients of a finitely generated residually finite group, for a falling sequence of normal subgroups with trivial intersection, have it exactly if the group is amenable (E. Guentner; J. Roe). There every place is deceived, up to distances that tend to infinity. The theorem says how few deceived places are enough: any share of at least `e^(-c r)` with a fixed `c < delta_P`. For 3-regular trees, for example, a share of `1.99^(-r)` is too much for property A, and a share of `2.01^(-r)` is not.

**Known before.** The proof only puts known things together: property A gives the metric sparsification property (J. Brodzki, G. Niblo, J. Spakula, R. Willett and N. Wright, [arXiv:1203.6169](https://arxiv.org/abs/1203.6169); H. Sako, [arXiv:1203.5496](https://arxiv.org/abs/1203.5496); the property is due to X. Chen, R. Tessera, X. Wang and G. Yu, [arXiv:0711.2093](https://arxiv.org/abs/0711.2093)), so all parts of the networks can be cut (compare G. Elek, [arXiv:1912.00806](https://arxiv.org/abs/1912.00806)), and then Theorem 2 of `small-separators-pretend-no-better-than-pieces` applies. The nearest results we know are about shares that tend to 1: a group that is not amenable has no sofic approximation with property A (V. Alekseev and M. Finn-Sell, [arXiv:1608.02242](https://arxiv.org/abs/1608.02242); see also T. Kaiser, [arXiv:1711.00413](https://arxiv.org/abs/1711.00413)). That a *fixed* share of deceived places excludes property A, if `Y` is not amenable, follows from known facts on limits of networks. In six web searches on 16 December 2026 we found no statement about shares that tend to 0; we read excerpts only. This is not a claim of priority.

**Not covered.** The case `c = delta_P`; whether the bound is sharp for every `Y` (for this the pieces of `Y`, with their own distances, should have property A together).

**Not true for a weaker condition.** If the networks only embed coarsely into a Hilbert space, all together, then the theorem is false: there are finite quotients of the free group with two generators that do this, although every place is deceived up to distances that tend to infinity (G. Arzhantseva, E. Guentner and J. Spakula, [arXiv:1101.1993](https://arxiv.org/abs/1101.1993)).

Proof in `property-a-networks-pretend-no-better-than-pieces-proof`. One independent AI reader checked claim and proof by hand and found them correct after small repairs; the repaired sentences and the proof of sharpness for hyperbolic groups, which this reader suggested, were not read again ([review](../research-reviews/property-a-networks-pretend-no-better-than-pieces-proof.md)). No human expert has checked it.
