---
rg: 2
id: flow-z3-connected-thirteen
kind: claim
title: A 5-edge-connected graph that is not Z_3-connected has fourteen disjoint vertex sets with exactly five boundary edges each
---
**Mostly found by others first.** Peiwei Wu and Qian Peng, *Three-flows with restrictions on bonds of orders eight, nine and ten*, Zenodo, 12 December 2026, https://doi.org/10.5281/zenodo.25119432, corollary to Theorem 2: a 5-edge-connected graph that is not Z_3-connected has at least fourteen pairwise disjoint connected shores of 5-edge cuts. All the consequences listed below follow from that. They also start from Jafari's density bound, and they give their own account of its proof. This page was landed on 16 December 2026 (06:04 UTC), four days after their paper and without knowledge of it. Their paper is a preprint and not refereed. Three AI readers of the project went through the proof of Theorem 1 line by line and found no gap; two of them also read the proofs of Theorem 2 and of the density bound. No human expert has checked them for us. What the first two read and what they did not: [report](../research-reviews/flow-wu-peng-three-flows-paper-read.md).

**What is left of ours** is one extra condition in the statement: at least two edges of each of the fourteen cuts lie in other bonds of size 5, 6 or 7. It makes a difference. Take four hubs and k adjacent pairs, and join every vertex of a pair to all four hubs. For k ≥ 4 the only bonds with at most seven edges are those around the 2k vertices of degree 5, and each of them shares just one edge with another one. So the statement below shows that the graph is Z_3-connected. For k ≥ 7 it has fourteen disjoint shores of 5-edge cuts, so their corollary does not decide it, and for k ≥ 35 it has too many essential bonds of order 8 for their Theorems 1 and 2.

**Statement.** Let G be a finite 5-edge-connected graph that is not Z_3-connected. Then G has at least fourteen pairwise disjoint connected vertex sets X with |δ(X)| = 5 such that at least two edges of δ(X) lie in other bonds of size 5, 6 or 7.

**Consequences.** A 5-edge-connected graph is Z_3-connected, and so has a nowhere-zero 3-flow, if it has
- at most thirteen vertices, or
- at most thirteen vertices of odd degree, or
- at most thirteen 5-edge cuts, or
- at most thirteen inclusion-minimal vertex sets with five boundary edges.

For odd degrees: a set with five boundary edges contains an odd number of odd vertices. For cuts: fourteen disjoint sets in a connected graph have different boundaries.

**What it rests on.** The bound of 3n − 7 edges for reduced graphs (`flow-z3-reduced-density`), which is Theorems 14 and 25 of Jafari, arXiv 2610.07034v4, a preprint of November 2026 that is not refereed. The rest of the proof is given in full in the route.

## Attempts

**Earlier wording of this page,** written before we knew the paper of Wu and Peng (search of 2026-12-15, which missed it). Li (arXiv 2005.00297, Theorem 4(d-ii) and Corollary 7) has the last two with seven. Jafari has the second with ten (arXiv 2610.07034v2, Corollary 14) and the first with eleven (v3, remark after Proposition 3.7).

**Limit.** The proof counts edges in a quotient and stops at 14 because a 5-regular graph on 14 vertices has exactly 3·14 − 7 edges. See also `flow-fractional-tree-method-limit`.
