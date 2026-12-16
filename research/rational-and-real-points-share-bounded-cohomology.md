---
rg: 2
id: rational-and-real-points-share-bounded-cohomology
kind: claim
title: "In every degree the group SL_n(Q) has the same bounded cohomology as the Lie group SL_n(R); over a global function field SL_n has none"
distinct_from:
  adelic-building-groups-have-no-bounded-cohomology: "That is the vanishing theorem for the finite adelic part. This is its use for the discrete group of rational points."
---

**Theorem.** Let `K` be a global field, that is, a finite extension of the rational numbers or of a field `F_q(t)`. Let `𝔾` be a connected, simply connected, almost `K`-simple algebraic group over `K`. Let `L` be the product of the Lie groups `𝔾(K_v)` over the archimedean places `v` of `K`. Then the inclusion of `𝔾(K)` in `L` induces an isomorphism

    H_cb^n(L; R)  ->  H_b^n(𝔾(K); R)      for every n >= 0.

If `K` has positive characteristic, then `L` is trivial and `𝔾(K)` is boundedly acyclic: `H_b^n(𝔾(K); R) = 0` for all `n > 0`.

**Examples.**

- `H_b^n(SL_d(Q); R) = H_cb^n(SL_d(R); R)` for all `n` and all `d >= 2`.
- `H_b^n(SL_d(Q(i)); R) = H_cb^n(SL_d(C); R)` for all `n`.
- `SL_d(F_q(t))` is boundedly acyclic for `d >= 2`. The same follows for `GL_d(K)` and `PGL_d(K)` over every global function field `K`.
- `H_b^2(SL_2(Q); R)` has dimension one (known, Burger and Monod), and `H_b^3` and `H_b^4` of `SL_2(Q)` are zero, since this is known for `SL_2(R)` (Burger and Monod in degree 3, Hartnick and Ott in degree 4). For comparison: `H_b^2` and `H_b^3` of `SL_2(Z)` have infinite dimension.

**Infinitely many primes are enough.** Let `S` be an infinite set of places of `K` that contains all archimedean ones. Let `C` be a compact open subgroup of the restricted product of the `𝔾(K_v)` over the `v` not in `S`, and let `Γ` be the group of all elements of `𝔾(K)` that lie in `C` at the places outside `S`. The theorem holds for `Γ` in place of `𝔾(K)`. Example: the ring `Z[1/p : p in S]` for any infinite set `S` of primes, and `Γ = SL_d` over this ring.

**The printed gap.** In *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products* (J. reine angew. Math. 640 (2010); [arXiv:0710.5361](https://arxiv.org/abs/0710.5361)) N. Monod proves that the restriction from `𝔾(A_K)`, the group over the adeles, to `𝔾(K)` is an isomorphism in all degrees (Corollary 1.14 in the journal). He recalls that Borel and Yang identified the ordinary cohomology of `𝔾(K)` with that of the archimedean part, and he writes: "In order to deduce from Corollary 1.14 a corresponding result in bounded cohomology, we would need a vanishing for p-adic groups and trivial coefficients." Monod proved this vanishing for each `p` in 2024 ([arXiv:2407.01709](https://arxiv.org/abs/2407.01709)). What was still needed is the vanishing for all `p` at once, with one bound. This is `adelic-building-groups-have-no-bounded-cohomology`. For finite sets `S` Monod's paper of 2024 has the theorem in the degrees `n < 2 * (sum of the local ranks over S)`, and in the case of `SL_2` over the rational numbers it is due to Bucher and Monod ([arXiv:1609.05013](https://arxiv.org/abs/1609.05013)).

So most of the proof is Monod's. The part that is new here is the step to infinitely many places.

**Search.** The same as on the page `adelic-building-groups-have-no-bounded-cohomology`: seven web searches, three searches of the arXiv, the text of the three papers above (the one of 2010 in part), and the index of this repository, 16 December 2026. We found no earlier statement in all degrees. MathSciNet and zbMATH were not searched.

**Status.** Proved in `rational-and-real-points-share-bounded-cohomology-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none; it did not have the cited books, so the theorems taken from them were not read in the original. No proof assistant was used, and no human expert has read it.

**What stays open.** Is `SL_n(k)` boundedly acyclic for every field `k` of positive characteristic? The theorem covers the finitely generated fields of transcendence degree one. Algebraic extensions of a finite field are easy: there `SL_n` is locally finite, so it is amenable.
