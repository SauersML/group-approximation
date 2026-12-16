---
rg: 2
id: rational-rotations-have-no-bounded-cohomology
kind: claim
title: "The group SO_3(Q) of rational rotations is boundedly acyclic, and so is SO_n(Q) for every n"
distinct_from:
  rational-and-real-points-share-bounded-cohomology: "That is the comparison with the real points for simply connected groups. This is the case where the real points are compact, for all semisimple groups."
---

A group `G` is *boundedly acyclic* if `H_b^n(G; R) = 0` for all `n > 0`. Amenable groups have this property. The rational rotations are far from amenable: they contain free groups, and this is the source of the Banach-Tarski paradox.

**Theorem.** Let `K` be a number field and `𝔾` a connected semisimple algebraic group over `K`, such that `𝔾(K_v)` is compact for every archimedean place `v`. Then the discrete group `𝔾(K)` is boundedly acyclic.

**Examples.**

- `SO_n(Q)` for every `n >= 1`: the rational matrices `A` with `A^T A = 1` and determinant one.
- `SO_3(Q)` is the group `H^*/Q^*`, where `H` is the algebra of Hamilton's quaternions with rational coefficients. The group of rational quaternions of norm one is boundedly acyclic as well.
- `SU_n` for the extension `Q(i)/Q`: the matrices `A` with entries in `Q(i)`, `A* A = 1` and determinant one.

**Infinitely many primes are enough.** Let `S` be an infinite set of primes. The rotations with entries in the ring `Z[1/p : p in S]` form a boundedly acyclic group. For one odd prime `p` this is false: `SO_3(Z[1/p])` has a free subgroup of finite index, and its second bounded cohomology has infinite dimension.

**Remark.** So every finitely generated free group lies in a countable group of 3 by 3 matrices that has no bounded cohomology. All quasimorphisms of the group `SO_3(Q)` are bounded, and all bounded classes of higher degree vanish. (The vanishing of `H_b^2` says that a quasimorphism is at bounded distance from a homomorphism to `R`. There is no nonzero one: a rotation is a product of two reflections `r_u r_w = (-r_u)(-r_w)`, and `-r_u`, `-r_w` are rational half-turns.)

**Search.** As on the page `rational-and-real-points-share-bounded-cohomology`. We found no earlier statement for `SO_3(Q)`. The nearest is Theorem D of Monod, [arXiv:2407.01709](https://arxiv.org/abs/2407.01709): for a finite set `S` of places the bounded cohomology vanishes in the degrees `n` with `0 < n <` twice the sum of the local ranks. His example is `SO_d(Z[1/p])` for `d >= 5` and `p` congruent to 1 modulo 4.

**Status.** Proved in `rational-rotations-have-no-bounded-cohomology-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none; it did not have the cited books, so the theorems taken from them were not read in the original. No proof assistant was used, and no human expert has read it.
