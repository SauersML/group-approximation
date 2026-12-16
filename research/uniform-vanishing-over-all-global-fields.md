---
rg: 2
id: uniform-vanishing-over-all-global-fields
kind: claim
title: "SL_d over every algebraic extension of F_q(t), and the rotations with totally real algebraic entries, have no bounded cohomology"
distinct_from:
  rational-and-real-points-share-bounded-cohomology: "That is about one global field at a time. This gives one constant for all global fields, for groups of bounded rank with compact archimedean points, and so reaches infinite algebraic extensions."
  rational-rotations-have-no-bounded-cohomology: "That is about number fields of finite degree. This includes the field of all totally real algebraic numbers."
---

A group `Γ` is *boundedly acyclic* if `H_b^n(Γ; R) = 0` for all `n > 0`. If `H_b^n(Γ; R) = 0`, then there is a constant `M` such that every bounded cocycle `c` of degree `n` is the coboundary of a cochain `b` with `|b| <= M |c|` (sup norms). The smallest such `M` is the `n`-th *vanishing modulus* of `Γ` (Fournier-Facio, Löh and Moraschini, [arXiv:2111.04305](https://arxiv.org/abs/2111.04305); independently Monod and Nariman, [arXiv:2111.04365](https://arxiv.org/abs/2111.04365)).

**Theorem 1 (one constant for all fields).** For all `n >= 1` and `r >= 1` there is a number `M(n, r)` with this property. Let `K` be any global field and `𝔾` any connected, simply connected, absolutely almost simple group over `K`, of absolute rank at most `r`, such that `𝔾(K_v)` is compact for every archimedean place `v`. Then the `n`-th vanishing modulus of `𝔾(K)` is at most `M(n, r)`.

If `K` has positive characteristic, there are no archimedean places and no condition.

**Theorem 2 (infinite algebraic extensions).**

1. Let `K` be an algebraic extension of `F_q(t)`, of finite or infinite degree. Let `𝔾` be a connected, simply connected, absolutely almost simple group over `K`. Then `𝔾(K)` is boundedly acyclic.
2. Let `K` be a totally real algebraic extension of the rational numbers, of finite or infinite degree. Let `𝔾` be such a group over `K`, and suppose that `𝔾` is compact over the real numbers for every embedding of `K` in `R`. Then `𝔾(K)` is boundedly acyclic.

**Examples.**

- `SL_d(K)`, `GL_d(K)` and `PGL_d(K)`, where `K` is the algebraic closure of `F_q(t)`, or the field of rational functions `k(t)` over the algebraic closure `k` of `F_q`.
- `SO_d(K)` for every `d`, where `K` is the field of all totally real algebraic numbers. (A number is totally real if all its conjugates are real. All numbers `cos(2 pi a/b)` are totally real, and the sines are among them. So `SO_3(K)` contains the rotations of order `m` about the coordinate axes for every `m`.)

**Why this is not automatic.** These groups are increasing unions of boundedly acyclic groups. It is not known whether such a union is always boundedly acyclic. A uniform bound on the vanishing moduli is enough ([arXiv:2111.04305](https://arxiv.org/abs/2111.04305), the proposition on directed unions). In degree two the modulus is always 1, so there it is automatic. The authors ask whether the analogue holds in higher degrees. We do not answer this in general. Theorem 1 provides the bound for the groups here.

**The idea.** Up to isomorphism there are only countably many groups as in Theorem 1. So all of them fit into one adelic group: the restricted product over all pairs of a group and a place. This is again a restricted product of building groups, times a compact group, so the vanishing theorem holds for it. One vanishing theorem gives one constant, by the open mapping theorem. (That one vanishing theorem for a product bounds the moduli of all factors was used before: by Monod and Nariman, and with direct sums in [arXiv:2311.16259](https://arxiv.org/abs/2311.16259). New here is that lattices are treated in this way, with the disjoint union of the quotients.)

**Search.** 16 December 2026: one web search on infinite algebraic extensions, those on the page `rational-and-real-points-share-bounded-cohomology`, and the index of this repository. We found no earlier statement. MathSciNet and zbMATH were not searched.

**Status.** Proved in `uniform-vanishing-over-all-global-fields-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none; its fifteen small corrections, among them two missing credits, are included. It took the vanishing theorem for adelic groups as given, and it did not have the cited books. No proof assistant was used, and no human expert has read it.

**What stays open.** Fields of larger transcendence degree, for example `SL_d(F_q(s,t))`. Also `SL_2` over the field of all algebraic numbers: this group is not boundedly acyclic, because the class of the hyperbolic volume does not vanish on it, and its bounded cohomology is to be computed. The archimedean places do not disappear, and their number grows.
