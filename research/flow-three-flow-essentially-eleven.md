---
rg: 2
id: flow-three-flow-essentially-eleven
kind: claim
title: Every 4-edge-connected, essentially 11-edge-connected graph has a nowhere-zero 3-flow
---
**Statement.** If a finite graph is 4-edge-connected and deleting at most ten edges never leaves two components that both contain an edge, then it has a nowhere-zero 3-flow.

**Relation to what is known** (search of 2026-12-15). Jiaao Li and Xinyuan Li (https://arxiv.org/abs/2609.08377) prove this with 41 in the main text and 23 in Appendix A (Theorem A.1) in place of 11. The proof here follows the plan of their Appendix A: split off the vertices of degree 4 with Mader's theorem, then count edges in all quotients of the result to find disjoint spanning trees. What is new is that three trees are enough, by `flow-interval-boundaries-from-trees`, where they use four, and a sharper count. Jafari (https://arxiv.org/abs/2610.07034v3, Proposition 5.2) also splits in this way and uses three trees, for graphs without bonds of size 6, 7 or 8. With 5 in place of 11 it would contain Tutte's 3-flow conjecture for 5-edge-connected graphs, and hence the full conjecture by Kochol's reduction.

**Limit of the method.** With 10 the degree condition would allow bipartite graphs with degrees 5 and 7, whose average degree is below 6, so counting edges is no longer enough.
