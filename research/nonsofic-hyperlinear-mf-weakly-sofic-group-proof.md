---
rg: 2
id: nonsofic-hyperlinear-mf-weakly-sofic-group-proof
kind: route
title: The group is a central quotient of a residually finite matrix group
target: nonsofic-hyperlinear-mf-weakly-sofic-group
requires: [central-quotients-of-residually-finite-groups-are-mf, central-quotients-of-rf-groups-are-weakly-sofic, dyadic-de-cornulier-thom-group-is-nonsofic]
---

`K_0(Z[1/2])` is a countable group of matrices over `Z[1/2]`. A nonzero element of `Z[1/2]` is divisible by only finitely many odd primes, so
reduction modulo odd primes shows that `K_0(Z[1/2])` is residually finite. The subgroup `z(Z)` is central. So `K` is a central quotient of a
countable residually finite group.

- **MF.** This is `(CQ2)` of the first requirement. The weak norm-corona form comes from `(CQ1)`: list the elements `g_i != 1` of `K` and take growing
  finite direct sums of the models for `g_1, ..., g_n`.
- **Weakly sofic.** This is the second requirement.
- **Hyperlinear.** By `(CQ1)` of the first requirement, for every `g != 1` in `K` there are maps `V_n : K -> U(d_n)` with
  `||V_n(xy) - V_n(x)V_n(y)|| -> 0` in operator norm for all `x, y`, and `liminf ||V_n(g) - I||_2 > 0` in the normalized Hilbert--Schmidt norm. The
  operator norm dominates the normalized Hilbert--Schmidt norm. So the `V_n` define a homomorphism from `K` to the unitary group of a tracial matrix
  ultraproduct that does not kill `g`. Hence every nontrivial element of `K` survives in a hyperlinear quotient. A countable group with this property
  embeds in a countable product of hyperlinear groups, and such a product is hyperlinear. This agrees with Thom, arXiv:0810.2180v1, Proposition 3.2 (cited as Proposition 3.3 of the published version in arXiv:2612.02968).
- **Not sofic.** This is the third requirement.
