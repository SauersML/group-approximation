---
rg: 2
id: right-angled-coxeter-flexible-stability-dichotomy
kind: claim
title: For right-angled Coxeter groups of graphs built from points and cycles by joins and clique gluings, flexible Hilbert-Schmidt stability fails exactly when F2 x F2 is a subgroup
distinct_from:
  polygon-coxeter-groups-are-flexibly-hs-stable: that is the case of one cycle, which is the main input here.
  virtual-f2xf2-retract-forbids-flexible-stability: that gives the negative half, for all graphs.
  chordal-abelian-graph-products-hs-stable: that gives strict stability for chordal graphs; here graphs with long induced cycles are allowed, and stability is flexible.
artifacts:
  - research/artifacts/ga-stability/racg_small_graphs.py
---
For a finite simple graph L let W_L = < s_v, v in L | s_v^2 = 1, [s_v,s_w] = 1 for each edge vw >. Let D be the smallest class of finite graphs that contains the one-vertex graph and all cycles C_n, n >= 4, and is closed under

- joins L_1 * L_2 (all edges between L_1 and L_2 are added);
- gluing two graphs along a complete subgraph (possibly empty) of both.

A *bad join* in L is an induced subgraph L_1 * L_2 in which L_1 and L_2 have three vertices and at most one edge each.

**Theorem.** For L in D the following are equivalent.

1. W_L is flexibly Hilbert-Schmidt stable.
2. W_L is very flexibly Hilbert-Schmidt stable.
3. W_L has no subgroup isomorphic to F_2 x F_2.
4. L has no bad join.

**The class D** contains all chordal graphs, all graphs without an induced path on four vertices (cographs), all outerplanar graphs, and all graphs with at most 5 vertices. Outerplanar graphs have no bad join, so *W_L is flexibly Hilbert-Schmidt stable for every outerplanar graph L*. By an exhaustive computation (the script in the artifacts), of the 156 graphs with 6 vertices, 145 are in D without a bad join, 3 are in D with a bad join, and 8 are not in D and have no bad join. The last 8 are not decided here; 5 of them have flexibly stable groups by `groups-with-a-flat-core-and-pages-are-hs-stable`, and 3 are open (`racg-stability-is-decided-by-f2xf2`).

**Trust.** That 2 implies 4 rests on unrefereed preprints of November and December 2026 (Ioana, Roydor, Ma), as explained in `virtual-f2xf2-retract-forbids-flexible-stability`. That 4 implies 1 does not. It uses `polygon-coxeter-groups-are-flexibly-hs-stable`, which is reviewed inside this project only.

**Literature (checked 2026-12-15).** For chordal graphs W_L is virtually free, and strict stability is known: Gerasimova and Shchepin, https://arxiv.org/abs/2305.08720; Spaas, https://arxiv.org/abs/2603.02058, Corollary 10 and Remark 11. The equivalence of 3 and 4 holds for all finite graphs by Genevois, https://arxiv.org/abs/2605.20419, Corollary 1.9; for L in D a direct proof is given.

**What it says about soficity.** Nothing new: Coxeter groups are linear, hence residually finite.
