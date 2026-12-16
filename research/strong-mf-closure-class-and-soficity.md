---
rg: 2
id: strong-mf-closure-class-and-soficity
kind: claim
title: Seven closure operations for exact groups that are MF in the strong sense, each of which also preserves soficity
distinct_from:
  gkmp-amalgam-product-mf-permanence: that is one of the closure theorems used here; this combines it with the others and adds the comparison with soficity.
  mf-permanence-never-creates-kazhdan-subgroups: that says that such operations never create an infinite Kazhdan subgroup; this says that the operations (P1)-(P7) never create a nonsofic group from sofic ones. The class in the other node allows arbitrary extensions, for which this is false.
  mf-reduced-passes-to-uniformly-exact-limits: that is the limit theorem for norms alone; here the traces are included.
---

**Definition.** A countable group `G` is *strongly MF* if for all finite `F` in `G` and `eps > 0` there are `d` and a map `u : G -> U(d)` with

    ||u(g) u(h) - u(gh)|| < eps  (g, h in F),     |tr u(g)| < eps  (g in F, g != 1),
    | ||sum_(g in F) c_g u(g)|| - ||sum_(g in F) c_g lambda(g)|| | < eps  (all |c_g| <= 1),

where `tr` is the normalized trace and `lambda` the left regular representation. This is "MF" in Gao, Kunnawalkam Elayavalli, Manzoor and Patchell (https://arxiv.org/abs/2603.24502) and definition 3 in the table of `brin-thompson-2v-fails-every-mf-definition`.

**The operations.** All groups are countable.

* (P1) Subgroups, directed unions, and overgroups of finite index.
* (P2) Direct products `A x B` and free products `A * B`.
* (P3) Amalgams `G *_H (H x L)`, where `H` is an intersection of subgroups of finite index of `G` and `L` is residually finite.
* (P4) Semidirect products `N x| L`, where `N` is finitely generated, residually finite and amenable.
* (P5) `(sum_I B) x| L` and `(*_I B) x| L`, where `L` permutes the coordinates through a transitive action on a countable set `I` whose point stabilizers are intersections of subgroups of finite index of `L`.
* (P6) Graph wreath products `(*_Gamma B) x| L`, where `B` is residually finite and the action of `L` on the countable graph `Gamma` is residually finite in the sense of Gao, Kunnawalkam Elayavalli and Mj (https://arxiv.org/abs/2607.29571, Definition 2.6). With `L = 1` this contains all graph products of copies of `B`.
* (P7) Limits `G` of sequences `G_n` of marked groups of a fixed finite rank that all have the same modulus of uniform exactness (Ozawa, https://arxiv.org/abs/2604.22412, Definition 27).

**Theorem.**

1. If the groups that go into one of these operations are exact and strongly MF, the resulting group is exact and strongly MF.
2. If the groups that go into one of these operations are sofic, the resulting group is sofic. For this neither exactness nor MF nor a common modulus is needed, and `N` in (P4) need not be amenable.

**What it means.** Start from any collection of exact strongly MF groups and apply the operations finitely or infinitely often. By part 1 everything obtained is exact and strongly MF. By part 2, if the starting groups are sofic, everything obtained is sofic. So (P1)--(P7) alone do not lead
from sofic groups to a nonsofic strongly MF group. One needs a nonsofic starting group or an operation that is not on this list. For the question `nonsofic-reduced-mf-group-finite-amenable-radical` this holds in particular for every nonsofic hyperbolic group.

**What is not covered.** The most important omission: extensions by an amenable normal subgroup `N` with exact strongly MF quotient, when there are operator-norm models whose traces vanish on `N \ {1}` (Schafhauser, https://arxiv.org/abs/2306.02498, Lemma 3.1; Rainone and Schafhauser, https://arxiv.org/abs/1601.06090, Theorem 3.9(2);
`trace-mf-lifts-through-amenable-normal-subgroups`). We do not know that this preserves soficity. It does not if `C*_r(SL_3(Z[1/2]))` is MF, by `de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf` together with `dyadic-de-cornulier-thom-group-is-nonsofic`, which rests on a preprint.

Toeplitz exactness (Gao and Kunnawalkam Elayavalli, https://arxiv.org/abs/2604.14106, Corollaries 1.2 and 1.3) treats general amalgams and HNN extensions. It needs strongly convergent models of the pieces that are compatible with the conditional expectations onto the edge groups, and it is not a closure theorem for groups. Part 2 has no counterpart there:
amalgams of sofic groups need not be sofic (`kt-pair-group-double-is-nonsofic`). Hayes (https://arxiv.org/abs/2610.30083, introduction) notes that reduced free products of MF algebras with traces are MF, with no exactness assumed. Other closure theorems may exist that we did not find in the search of 2026-12-15.

**Credit.** Part 1 collects theorems of the papers above. For (P3)--(P7) it rests on three arXiv preprints of 2026: 2603.24502, 2607.29571 and 2604.22412. Part 2 does not use them. We add only the bookkeeping: traces, exactness, and the order in which the operations may be applied. Part 2 uses the same approximating groups as those papers, and its single cases are known:

* (P1), (P2): Elek and Szabo. (P7): standard.
* (P3): follows from Gao, Kunnawalkam Elayavalli, Mj, https://arxiv.org/abs/2408.11724, Corollary 1.3.
* (P4): Arzhantseva and Gal, https://arxiv.org/abs/1312.7682; here `fg-rf-kernel-split-extensions-preserve-soficity`.
* (P5): Gao, Kunnawalkam Elayavalli, Patchell, https://arxiv.org/abs/2401.04945, Theorems 3.6 and 3.7, for sofic actions; the actions in (P5) are sofic, since they are residually finite (2607.29571, Example 2.8(2)). Here `gkp-wreath-permanence-theorem` and `gkp-free-generalized-wreath-soficity`.
* (P6): the same authors, https://arxiv.org/abs/2408.15470, Theorem 1.12, for sofic actions; for `L = 1` also `graph-products-preserve-sofic-and-hyperlinear`.

What is added is the comparison of the two lists. We found no earlier statement of it.
