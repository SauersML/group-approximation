---
rg: 2
id: discovery-rate-by-weights-and-by-pieces
kind: claim
title: "The discovery rate is the least logarithm of a factor by which weights must change in one step in finite pictures of the group; with finite pieces of the group in place of finite worlds the rate of a careful explorer is the growth rate, and that of a random walker the entropy, for all groups with rapid decay"
distinct_from:
  finite-worlds-fool-nearly-all-or-exponentially-few: "That defines the discovery rate by shares. Here it is described by weights, and the values for finite pieces of the group are found."
  forgetting-is-the-exponent-of-a-random-traveller: "That page answers the question whether the discovery rate and the forgetting rate are one number, for all finite worlds: they are two, and F <= l c. Here are two additions: weights, and the same table for finite pieces of the group, where the values are known."
  small-separators-pretend-no-better-than-pieces: "That page uses the values for pieces from here and shows that they also hold for planar worlds and other families."
---

**Setting.** `G` is an infinite group, `S` a finite set of letters; each letter `s` stands for an element `[s]`, and every element of `G` is a product of letters. A *world* is a finite set `X` with one permutation `g_s` for each letter. A point `x` is *right up to radius `r`* if for all words `u`, `v` of at most `r` letters and inverse letters `u x = v x` exactly if `u = v` in `G`. Let `a(r)` be the supremum of the share of these points over all worlds, and `delta(G, S) = lim - log a(r)/r` the *discovery rate* (`finite-worlds-fool-nearly-all-or-exponentially-few`; there it is called `rate(G,S)`). Logarithms are natural.

**Theorem 1 (weights).** For `K >= 1` the following are equivalent.

1. `log K >= delta(G, S)`.
2. For all `K' > K`, `n` and `eps > 0` there are a world `X` and a probability `p > 0` on `X` such that `1/K' <= p(g_s x)/p(x) <= K'` for all `x` in `X` and all letters `s`, and such that the points that are right up to radius `n` have together the weight at least `1 - eps`.

So every factor above `e^delta` is enough for the change of the weight in one step, and none below `e^delta`.

**Theorem 2 (finite pieces of `G`).** For finite `P` in `G` let `int_r P` be the set of the `x` with `gx` in `P` for all `|g| <= r`, where `|g|` is the length by letters and inverse letters. Let `mu` be a probability on `S` with `mu(s) > 0` for all `s`; `v` the growth rate of `G`; `h` the asymptotic entropy and `l` the speed of the random walk with law `mu`. For `0 < eps < 1` let

    a_P(r) = sup over P of |int_r P| / |P|,
    b_P(t) = sup over P of the share of the x in P with  Prob( [s_j] ... [s_1] x is in P for all j <= t ) >= 1 - eps.

Let `delta_P = lim - log a_P(r)/r` and `F_P = limsup - log b_P(t)/t`. Then `delta_P <= v`, `F_P <= h` and `F_P <= l delta_P`. If `G` has the property of rapid decay (for example free groups and all hyperbolic groups), then `delta_P = v`, and `F_P = h` for every `eps`, also as a limit. Both numbers are 0 exactly if `G` is amenable.

So the theorem `F <= l c` of `forgetting-is-the-exponent-of-a-random-traveller` (there `c` is `delta`) and Guivarc'h's inequality `h <= l v` are two rows of one table: for finite pieces the careful explorer has the rate `v` and the random walker the rate `h`; for all finite worlds the rates are `delta` and `F`.

**Theorem 3 (weights do not help an action that preserves the measure).** Let `G` be a finitely generated group that is not sofic, and `S` a finite symmetric generating set whose unlabelled Cayley graph is not a limit of finite graphs (such an `S` exists by `rigid-graphs-are-limits-iff-their-group-is-sofic`). Then for no `K` a free action of `G` that preserves a probability measure is a limit of `K`-weighted finite graphs in the sense of G. Elek ([arXiv:1908.10170](https://arxiv.org/abs/1908.10170), Definition 16.2). So Conjecture 16.1 there, the weighted form of the question of Aldous and Lyons, is false as we read it, for every `K > 1`: it speaks of all actions whose densities lie between `1/K` and `K`, and this includes the density 1. This says nothing about actions without an invariant measure.

**What is known.** Theorem 2 puts known facts together: rapid decay is due to Haagerup for free groups, and to Jolissaint and de la Harpe for hyperbolic groups; that the entropy counts typical places is due to Kaimanovich and Vershik and to Derriennic. The least mean information `sum mu(s) KL(s p || p)` over all probabilities `p` on `G`, not only stationary ones, is studied by E. Sayag and Y. Shalom (*Entropy, ultralimits and the Poisson boundary*, Groups Geom. Dyn. 19 (2025), [arXiv:2202.06607](https://arxiv.org/abs/2202.06607)) and E. Sayag ([arXiv:2204.11112](https://arxiv.org/abs/2204.11112)); they also remark that a weight on all of `G` whose changes in one step are as close to 1 as one likes exists only if `G` has subexponential growth. Finite graphs with weights that change at most by a factor `K` along each edge are in Elek's paper; there (Section 18) balls of hyperbolic groups get weights that fall with the growth rate, so that nearly everybody is deceived by weight. This is the easy half of Theorem 1 for pieces. That the question of Aldous and Lyons itself (without weights) has the answer no is due to Bowen, Chapman, Lubotzky and Vidick (2024). The proof of Theorem 3 does not use that the action is free, so if the conjecture is also meant for actions that are not free, already their result gives a counterexample. We found no earlier form of Theorem 1 in four web searches on 16 December 2026, and read these papers only in part. This is not a claim of priority.

**Not covered.** We know no value of `delta(G, S)` for a group that is not sofic.

Proof in `discovery-rate-by-weights-and-by-pieces-proof`; for readers from outside in `notes/how-far-from-finite.md`. Two independent AI readers checked the proof by hand and found it correct ([review](../research-reviews/discovery-rate-by-weights-and-by-pieces-proof.md)). No human expert has checked it.
