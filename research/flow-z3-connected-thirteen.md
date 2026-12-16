---
rg: 2
id: flow-z3-connected-thirteen
kind: claim
title: A 5-edge-connected graph that is not Z_3-connected has fourteen disjoint vertex sets with exactly five boundary edges each
---
**Statement.** Let G be a finite 5-edge-connected graph that is not Z_3-connected. Then G has at least fourteen pairwise disjoint connected vertex sets X with |δ(X)| = 5 such that at least two edges of δ(X) lie in other bonds of size 5, 6 or 7.

**Consequences.** A 5-edge-connected graph is Z_3-connected, and so has a nowhere-zero 3-flow, if it has
- at most thirteen vertices, or
- at most thirteen vertices of odd degree, or
- at most thirteen 5-edge cuts, or
- at most thirteen inclusion-minimal vertex sets with five boundary edges.

For odd degrees: a set with five boundary edges contains an odd number of odd vertices. For cuts: fourteen disjoint sets in a connected graph have different boundaries.

**What it rests on.** The bound of 3n − 7 edges for reduced graphs (`flow-z3-reduced-density`), which is Theorems 14 and 25 of Jafari, arXiv 2610.07034v4, a preprint of November 2026 that is not refereed. The rest of the proof is given in full in the route.

**Relation to what is known** (search of 2026-12-15). Li (arXiv 2005.00297, Theorem 4(d-ii) and Corollary 7) has the last two with seven. Jafari has the second with ten (arXiv 2610.07034v2, Corollary 14) and the first with eleven (v3, remark after Proposition 3.7).

**Limit.** The proof counts edges in a quotient and stops at 14 because a 5-regular graph on 14 vertices has exactly 3·14 − 7 edges. See also `flow-fractional-tree-method-limit`.
