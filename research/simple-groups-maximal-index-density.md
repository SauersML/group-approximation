---
rg: 2
id: simple-groups-maximal-index-density
kind: claim
title: For every nonabelian finite simple group except A5 the multiples of its subgroup indices have density at most 1/Π
artifacts: [research/artifacts/op-rings/simple_density_check.py]
---
For a finite group `S` let `δ(S)` be the density of the set of integers divisible by the index of some proper subgroup of `S`. For a positive integer `n` let `Π(n)` be the product of `p/(p-1)` over the primes `p` dividing `n`.

**Statement.** Let `S` be a nonabelian finite simple group, not isomorphic to `A_5`. Then

`Π(|Aut S|) · δ(S) <= 1`.

In particular `Π(|S|) · δ(S) <= 1`. Equality holds for `S = A_6`. For `A_5` both products are `5/4`.

The largest values computed exactly, after `A_6`, are `15/16` for `A_8` and `7/8` for `L_2(7)` and `A_7`. The proof uses the classification of finite simple groups, the published bounds on maximal subgroups collected by M. Garonzi and L. Margolis, https://arxiv.org/abs/2509.25118 (version 2; to appear in Algebra & Number Theory), and tables of maximal subgroups for 20 small groups.

**Use.** [[herzog-schoenheim-isomorphic-composition-factors]] and [[herzog-schoenheim-one-nonabelian-factor-type]].
