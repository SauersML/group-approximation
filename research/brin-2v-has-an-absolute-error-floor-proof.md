---
rg: 2
id: brin-2v-has-an-absolute-error-floor-proof
kind: route
title: An element of 2V with a wandering brick moves a copy of 2V to infinitely many disjoint places
target: brin-2v-has-an-absolute-error-floor
requires:
  - fixed-quality-suffices-for-lamplighter-groups
  - brin-2v-trivial-maps-to-matrix-ideal-quotients
---
**Part 1.** `H` is countable, as a subgroup of `Gamma`, and nontrivial, as it is not hyperlinear. Part 2 of `fixed-quality-suffices-for-lamplighter-groups` gives such a set in the subgroup. Whether `xyz = 1` holds for elements of `S` does not depend on the group in which `S` is considered.

**Part 2.** `2V` acts on the square `C x C` of the Cantor set `C` of all infinite words in 0 and 1. A *brick* is a set `uC x vC` with finite words `u, v`. The elements of `2V` are the bijections that cut the square into finitely many bricks and map each brick onto a brick by changing the prefixes of both coordinates.

Let `f: C -> C` be given by `f(00w) = 0w`, `f(01w) = 10w`, `f(1w) = 11w`, and let `s(w, v) = (f(w), v)`. So `s` is in `2V`. Let `D` be the set of words that begin with `01`. For `k >= 1`, `f^k(D)` is the set of words that begin with `1^k 0`, and `f^(-k)(D)` the set of words that begin with `0^(k+1) 1`. So the bricks `B_k = s^k(D x C)`, `k` in `Z`, are pairwise disjoint.

Let `G_0` be the group of the elements of `2V` that fix every point outside `B_0`. The bijection `(w, v) -> (01w, v)` from `C x C` to `B_0` carries `2V` to `G_0`: an element of `2V`, moved to `B_0` and extended by the identity, is again in `2V`; and an element of `G_0` maps `B_0` to itself, by changes of prefixes that all begin with `01` in the first coordinate, and these two letters can be deleted. So `G_0` is isomorphic to `2V`. The groups `G_k = s^k G_0 s^(-k)`, with `s G_k s^(-1) = G_(k+1)`, are supported on disjoint bricks. So they commute and generate their direct sum `K`. Every element of `K` maps each `B_k` to itself, and `s^m` does not for `m` not 0. So `K` and `s` generate a group isomorphic to `2V wr Z`.

`2V` is not hyperlinear, by `brin-2v-trivial-maps-to-matrix-ideal-quotients`. So part 1 applies with `H = Gamma = 2V`.

**Part 3.** `Gamma` contains `Z`, so it is not trivial. The assumption passes to finite subsets of the subgroup `Gamma wr Z`. By part 1 of `fixed-quality-suffices-for-lamplighter-groups`, this subgroup and `Gamma` are hyperlinear. QED
