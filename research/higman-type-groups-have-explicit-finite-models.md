---
rg: 2
id: higman-type-groups-have-explicit-finite-models
kind: claim
title: The cyclic amalgams of BS(1,m) on five or more generators act on explicit finite sets that show they are sofic
distinct_from:
  higman-groups-on-five-or-more-generators-are-sofic: that proves soficity for all nonzero exponents by a theorem on amalgams and amenable quotients; here the exponents are one m >= 2, and the finite sets and permutations are written down, with a proof by counting.
---
**Theorem.** Let `m >= 2` and `k >= 5`, and let `Gamma = < a_1, ..., a_k | a_i^(-1) a_(i+1) a_i = a_(i+1)^m, i in Z/k >`.
There are finite nonempty sets `Z_n` (`n = 1, 2, ...`) with permutations `a_1, ..., a_k` of `Z_n`, given by explicit formulas, such that

* every defining relator fixes a proportion of the points of `Z_n` that tends to 1;
* for every word `w` that is not 1 in `Gamma`, the proportion of points of `Z_n` moved by `w` tends to 1.

The same holds for the group `< a_1, ..., a_k, t | t^k = 1, t a_i t^(-1) = a_(i+1), relators of Gamma >`. So both groups are sofic.

The proof uses finite sets, free groups and counting. It uses no amenability and no theorem on amalgams.

**Relation to the first proof.** Soficity of these groups is a special case of
`higman-groups-on-five-or-more-generators-are-sofic`, which came first and covers all nonzero exponents. The cut of the cycle along
`< a_1, a_3 >` and the use of a wreath product with `a_3` as its lamps are taken from that proof. New here are the explicit
sets and the elementary argument.
