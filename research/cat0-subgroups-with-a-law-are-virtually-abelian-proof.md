---
rg: 2
id: cat0-subgroups-with-a-law-are-virtually-abelian-proof
kind: route
title: "Positive drift makes short words in two random elements geodesic; zero drift gives a flat or a smaller CAT(0) group"
target: cat0-subgroups-with-a-law-are-virtually-abelian
requires: []
---

**Quoted.**

- **(Iz)** Izeki, *Isometric group actions with vanishing rate of escape on CAT(0) spaces*, GAFA 33 (2023), in the form of Theorem 2.4 of [arXiv:2603.26158](https://arxiv.org/abs/2603.26158): if a finitely generated group acts by isometries on a proper CAT(0) space and has zero drift for one symmetric generating measure with finite second moment, then it fixes a point at infinity or preserves a flat (a point is a flat of dimension 0).
- **(T)** Theorem 1.1 of the same paper: torsion subgroups of CAT(0) groups are finite.
- **(R)** Ruane, *Dynamics of the action of a CAT(0) group on the boundary*, Geom. Dedicata 84 (2001): the centralizer of an element `t` of infinite order of a CAT(0) group acts cocompactly on `Min(t)`.
- **(S)** Solvable subgroups of CAT(0) groups are virtually abelian (Bridson and Haefliger, Chapter II.7).
- **(AB)** Adams and Ballmann, *Amenable isometry groups of Hadamard spaces*, Math. Ann. 312 (1998): amenable subgroups of CAT(0) groups are virtually abelian.

**Lemma 1 (after the block-swap lemma).** Let a group `H` act by isometries on a complete CAT(0) space `Y`, and let `mu` be a finitely supported symmetric probability measure on `H` with positive drift `l`. Then for every `r` there are `a, b in H` such that every nontrivial reduced word of length at most `r` in `a, b` moves a given point `y`.

*Proof.* Let `A_1, A_2, B_1, B_2` be independent products of `m` independent factors with law `mu`, and put `a = A_1 A_2`, `b = B_1 B_2`. A reduced word `w` of length `s` in `a, b` is a product of `2s` blocks `C_1 C_2 ... C_(2s)`, where each `C_i` is one of the four elements or its inverse. Two neighbours `C_i, C_(i+1)` always come from two different ones of the four: inside a letter this is clear, and between two letters the only exception would be a letter followed by its inverse. So `C_i` and `C_(i+1)` are independent. Since `mu` is symmetric, each `C_i` has law `mu^(*m)` and each `C_i C_(i+1)` has law `mu^(*2m)`. Hence `d(y, C_i y)/m -> l` and `d(y, C_i C_(i+1) y)/m -> 2l` in probability as `m` grows.

There are finitely many words of length at most `r`. So for a sequence of values of `m` we can choose fixed elements for which all these limits hold. Divide the metric by `m` and pass to an ultralimit, a CAT(0) space. The points `y, C_1 y, C_1 C_2 y, ...` give a path of `2s` segments of length `l`, and any two consecutive segments form a geodesic of length `2l`. So the path is a local geodesic, hence a geodesic, and `d(y, w y) = 2 s l m + o(m) > 0` for large `m`. []

**Lemma 2.** Let `G` act properly and cocompactly on a proper CAT(0) space `X`. Suppose that a finitely generated subgroup `H` fixes a point `x` at infinity. Then `H` centralizes an element `t in G` of infinite order. Let `N` be the centralizer of `t` in `G`. Then `N/<t>` is a CAT(0) group for a space `Z` with `Min(t) = Z x R`, and the largest dimension of a flat in `Z` is smaller than in `X`.

*Proof.* Let `c` be a ray to `x`, `S` a finite generating set of `H`, and `K` a compact set with `G K = X`. The numbers `d(c(n), s c(n))` are bounded for `s in S`. Choose `g_n in G` with `g_n c(n) in K`. Then the elements `g_n s g_n^(-1)` lie in a finite set, so for infinitely many `n` they do not depend on `n`, for all `s in S`. For two such `m, n` the element `g_m^(-1) g_n` centralizes `H`. For fixed `m` infinitely many of these elements are different, because `c(n)` leaves every bounded set. So the centralizer of `H` in `G` is infinite, and by (T) it contains an element `t` of infinite order.

By (R), `N` acts cocompactly on `Min(t) = Z x R`, by an isometry on `Z` and a translation on `R`, since it commutes with `t`. So `N/<t>` acts cocompactly on `Z`. The action is proper: if `n in N` moves a point of a ball `B` of `Z` into `B`, then after multiplying `n` by a power of `t` it moves a point of `B x [0,|t|]` a bounded distance, and only finitely many elements do this. A flat in `Z` times `R` is a flat in `X`. []

**Proof of the theorem.** Let `H` be a subgroup of the CAT(0) group `G` with space `X`, and suppose that for some `r` every pair in `H` has a nontrivial relation of length at most `r`. We show that `H` is virtually abelian, by induction on the largest dimension of a flat in `X`. This number is finite because `X` is proper and cocompact. If it is 0, then `X` is bounded and `G` is finite.

*`H` finitely generated.* By Lemma 1 the drift of `H` is zero for a symmetric measure on a finite generating set. By (Iz) there are two cases. If `H` preserves a flat, it acts properly on it by Euclidean isometries, so it is virtually abelian by Bieberbach's theorem. If `H` fixes a point at infinity, take `t`, `N` and `Z` from Lemma 2. The image of `H` in `N/<t>` has the same property with the same `r`, so it is virtually abelian by induction. The kernel of `H -> N/<t>` is central in `H`. So a subgroup of finite index in `H` is nilpotent, and `H` is virtually abelian by (S).

*`H` arbitrary.* All its finitely generated subgroups are virtually abelian. So `H` is amenable, and it is virtually abelian by (AB).

A law in `k` letters gives a law in two letters, since the free group of rank `k` embeds in the free group of rank 2. If this law has length `r`, every pair in `H` has a nontrivial relation of length at most `r`. []

**Scope.** Lemma 1 needs no properness and no finite dimension. So in every complete CAT(0) space a group with a law has zero drift for every finitely supported symmetric measure. The length of the blocks depends on `r`; this is why the proof does not give a free group.
