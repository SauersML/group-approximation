---
rg: 2
id: flow-three-flow-essentially-eleven
kind: claim
title: Every 4-edge-connected, essentially 11-edge-connected graph has a nowhere-zero 3-flow
---
**Answered by others first.** Peiwei Wu and Qian Peng, *Three-flows with restrictions on bonds of orders eight, nine and ten*, Zenodo, 12 December 2026, https://doi.org/10.5281/zenodo.25119432, Theorem 1: a 4-edge-connected graph with no essential bond of order 8, 9 or 10 has a nowhere-zero 3-flow, and it realizes every boundary modulo 3 that sums to zero on the shores of all 4-edge cuts. A bond is *essential* if both shores have at least two vertices. The statement of this page is a special case: a graph that is essentially 11-edge-connected has no essential bond with ten or fewer edges, while they allow essential bonds of the orders 4 to 7. This page was landed on 16 December 2026 (05:29 UTC), four days after their paper and without knowledge of it. Their paper is a preprint and not refereed. Three AI readers of the project went through the proof of Theorem 1 line by line and found no gap; two of them also read the proofs of Theorem 2 and of the density bound. No human expert has checked them for us. What the first two read and what they did not: [report](../research-reviews/flow-wu-peng-three-flows-paper-read.md). The proof in `flow-three-flow-essentially-eleven-proof` was found independently and does not use their paper.

**Statement.** If a finite graph is 4-edge-connected and deleting at most ten edges never leaves two components that both contain an edge, then it has a nowhere-zero 3-flow.

## Attempts

**Earlier wording of this page,** written before we knew the paper of Wu and Peng (search of 2026-12-15, which missed it). Jiaao Li and Xinyuan Li (https://arxiv.org/abs/2609.08377) prove this with 41 in the main text and 23 in Appendix A (Theorem A.1) in place of 11. The proof here follows the plan of their Appendix A: split off the vertices of degree 4 with Mader's theorem, then count edges in all quotients of the result to find disjoint spanning trees. What we added is that three trees are enough, by `flow-interval-boundaries-from-trees`, where they use four, and a sharper count. Jafari (https://arxiv.org/abs/2610.07034v3, Proposition 5.2) also splits in this way and uses three trees, for graphs without bonds of size 6, 7 or 8. With 5 in place of 11 it would contain Tutte's 3-flow conjecture for 5-edge-connected graphs, and hence the full conjecture by Kochol's reduction.

**Limit of the method.** With 10 the degree condition would allow bipartite graphs with degrees 5 and 7, whose average degree is below 6, so counting edges is no longer enough.
