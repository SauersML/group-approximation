---
rg: 2
id: groups-with-a-flat-core-and-pages-are-hs-stable
kind: claim
title: Hyperbolic polygons with one free side and products can be attached like pages to a virtually abelian core, and the group stays flexibly Hilbert-Schmidt stable
root: true
distinct_from:
  right-angled-coxeter-flexible-stability-dichotomy: that builds graphs from points and cycles by joins and gluings along complete graphs, so all edge groups are finite; here the edge groups are infinite.
  surface-gluing-preserves-flexible-hs-stability: there one surface with genus is glued to an arbitrary stable group and only the surface is corrected; here the pieces have no genus and several of them share a boundary.
  polygon-coxeter-groups-are-flexibly-hs-stable: that is the case of a cycle, a core with one pair and two pages (a path of length 2 counts as a product page).
artifacts:
  - research/artifacts/ga-stability/fold_check.js
---
For a finite simple graph L let W_L be its right-angled Coxeter group: one generator of order 2 for each vertex, and generators of adjacent vertices commute. *Flexibly Hilbert-Schmidt stable* means: for every sequence of maps f_i: G -> U(d_i) with ||f_i(gh) - f_i(g)f_i(h)||_2 -> 0 for all g, h there are representations r_i of G on C^{D_i}, D_i >= d_i, D_i/d_i -> 1, with ||p_i r_i(g) p_i - f_i(g)||_2 -> 0 for all g, where p_i is the projection onto C^{d_i} and the norm is normalised by d_i.

**The core.** Let L_0 be a finite graph that is the join of single vertices c_1,...,c_q and of pairs {a_j,b_j}, j = 1,...,p, of non-adjacent vertices. So K = W_{L_0} is the product of q groups of order 2 and p infinite dihedral groups.

**The pages.** Let G be obtained from K by finitely many amalgamations K *_{K_l} H_l, each of one of two kinds:

- *product page:* K_l = W_J for a set J of vertices of L_0 such that a_j is in J whenever b_j is in J, and H_l = K_l x G_l with a finitely generated flexibly Hilbert-Schmidt stable group G_l;
- *path page:* K_l = < a_j, b_j > x W_{J'} and H_l = W_Q x W_{J'}, for some j, a path Q of length at least 3 from a_j to b_j, and a set J' (possibly empty) of vertices of L_0, each of which is one of the c_i or belongs to a pair {a_k,b_k} with k < j; again a_k is in J' whenever b_k is in J'.

**Theorem.** G is flexibly Hilbert-Schmidt stable.

**For graphs: a third move.** Besides joins and gluings along complete subgraphs, one may start from L_0 and attach to it new graphs L_l with W_{L_l} flexibly stable, each joined completely to a set J as above, and new paths of length at least 3 between the two vertices of a pair, where all inner vertices of the path may in addition be joined completely to a set J' as above. The result has a flexibly stable group. Examples:

1. *two vertices joined by any number of internally disjoint paths, each of length at least 2, without other edges* (core: the two vertices). The smallest one that is not covered by `right-angled-coxeter-flexible-stability-dichotomy` has paths of lengths 2, 2 and 3;
2. *K_{3,3} without one edge* (core: a cycle of length 4, that is, two pairs; two product pages). For K_{3,3} itself the group contains F_2 x F_2 and is not flexibly stable, given preprints of November and December 2026 (`virtual-f2xf2-retract-forbids-flexible-stability`);
3. *a cycle of length at least 5 and one more vertex c, joined to all vertices of the cycle except one, s* (core: c and the two neighbours u, z of s; s gives a product page, and the rest of the cycle, a path from u to z joined to c, gives a path page).

**The idea in plain words.** All pieces must agree on the core. The core is almost commutative, so its angles can be rounded to finitely many values, and everything that commutes with one of the parts W_J allowed above still commutes with the rounded part. The only pieces that resist are the hyperbolic ones. For them, `path-mirror-groups-accept-rounded-ends` says that they accept every sufficiently fine rounding of their boundary. The reason is that a continuum of small pieces can be folded into large irreducible ones without touching the boundary (`small-mirror-tuples-fold-with-fixed-ends`), and that large pieces are corrected by a heat flow that does not move the boundary (`path-mirrors-gap-gives-fixed-end-representation`). If a part of the core commutes with such a piece, that part is rounded first, and each of its finitely many isotypic blocks is treated separately. This is why the pairs need an order.

**Trust.** Proved in this repository and read by independent AI agents only. None of the preprints on F_2 x F_2 is used for the theorem.

**Literature (searched 2026-12-16, WebSearch, results from arXiv; nothing from Zenodo appeared).** We found no earlier result on flexible Hilbert-Schmidt stability of amalgams over infinite dihedral or cyclic groups of this kind. Known: chordal graphs (Spaas, https://arxiv.org/abs/2603.02058), and amalgams over finite groups (Gerasimova and Shchepin, https://arxiv.org/abs/2305.08720). The groups of example 1 are well studied in geometric group theory because of their relation to surfaces glued along curves, see Hruska, Stark and Tran, https://arxiv.org/abs/1705.01361.

**What it says about soficity.** Nothing new: if the G_l are right-angled Coxeter groups, then G is a Coxeter group, hence linear and residually finite.
