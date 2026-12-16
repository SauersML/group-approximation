---
rg: 2
id: adelic-building-groups-have-no-bounded-cohomology
kind: claim
title: "A restricted product of infinitely many groups acting strongly transitively on Euclidean buildings has no bounded cohomology, if their Weyl groups have bounded order"
distinct_from:
  tape-groups-multiply-bounded-classes: "That is about discrete groups built from locally constant functions. This is about locally compact restricted products, such as the finite adelic points of SL_n."
---

**Setting.** Let `V` be a countable set. For every `v` in `V` let `B_v` be a locally finite irreducible Euclidean building with its complete system of apartments, for example a locally finite tree without leaves. Let `G_v` be a locally compact second countable group that acts on `B_v` by type preserving automorphisms, continuously, properly and strongly transitively. So the stabilisers of vertices are compact and open. (Strongly transitively: transitively on pairs of an apartment and a chamber in it.) Let `K_v < G_v` be a compact open subgroup, and suppose that for almost all `v` it is the stabiliser of a vertex `o_v` of `B_v`. "Almost all" means: all but finitely many. Let

    G = restricted product of the G_v with respect to the K_v.

These are the sequences `(g_v)` with `g_v` in `K_v` for almost all `v`. The product of the `K_v` is an open compact subgroup.

**Theorem.** Suppose that the orders of the spherical Weyl groups of the `B_v` are bounded. Then the continuous bounded cohomology `H_cb^n(G; R)` is zero for every `n > 0`.

**Example.** `SL_d` over the finite adeles of the rational numbers. Here `B_v` is the building of `SL_d(Q_p)`, and the Weyl group is the symmetric group on `d` letters for every prime `p`.

**What was known, and what is new.** For a finite set `V` this is a theorem of N. Monod, *Flatmates and the bounded cohomology of algebraic groups*, [arXiv:2407.01709v3](https://arxiv.org/abs/2407.01709v3), Theorem B; for trees it is due to M. Bucher and N. Monod, [arXiv:1609.05013](https://arxiv.org/abs/1609.05013). Finite products follow from one factor. An infinite restricted product does not follow in this way: the constants in the proof grow with the number of factors, and bounded cohomology does not commute with increasing unions. (For discrete groups it is known that a uniform bound is enough to pass to a directed union: Fournier-Facio, Löh and Moraschini, [arXiv:2111.04305](https://arxiv.org/abs/2111.04305).) The new step is a bound that does not depend on the number of factors. The proof takes over Monod's two tools, support control and the uniform nerve principle, and adds one remark:

> `n` families of flats give, at each place `v`, a nerve on a fixed number `N` of labels. There are only finitely many simplicial complexes on `N` labels. So the places fall into finitely many types, and it is enough to mix the flats type by type, not place by place.

**A combinatorial form.** Let `X` be the set of families `(x_v)` of vertices with `x_v = o_v` for almost all `v`. Call a finite subset of `X` *flat* if for every `v` its coordinates at `v` lie in a common apartment. If the orders of the Weyl groups are bounded, then the simplicial complex of flat subsets of `X` is uniformly acyclic: it has a contracting homotopy which is bounded in every degree.

**Search.** 16 December 2026: seven web searches (adelic groups, infinite sets of places, restricted products, Zenodo, papers that cite Monod's), three searches of the arXiv by title and abstract, the full text of the two papers above and of Monod's paper of 2010 ([arXiv:0710.5361](https://arxiv.org/abs/0710.5361)), and the index of this repository. We found no earlier statement for infinitely many factors. MathSciNet and zbMATH were not searched.

**Status.** Proved in `adelic-building-groups-have-no-bounded-cohomology-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none; it also gave a second proof of Corollary 4, which is now a remark there; it did not have the cited books, so the theorems taken from them were not read in the original. No proof assistant was used, and no human expert has read it.
