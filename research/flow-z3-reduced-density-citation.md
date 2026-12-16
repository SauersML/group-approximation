---
rg: 2
id: flow-z3-reduced-density-citation
kind: route
title: Import of Theorems 14 and 25 of Jafari's Modular Nash–Williams Theorem
target: flow-z3-reduced-density
requires: []
---
**By citation.** Amir Jafari, *The Modular Nash–Williams Theorem*, https://arxiv.org/abs/2610.07034v4 (4 November 2026, preprint, not refereed), read on 2026-12-15. Verbatim:

> Theorem 14 (Reduced density). Every Z_3-reduced graph is simple and (3, 6)-sparse. Consequently every three-flow-critical graph on n vertices has at most 3n − 6 edges.

> Theorem 25. Every (3, 6)-tight graph on at least five vertices is strongly Z_3-connected. Consequently every Z_3-reduced graph, and in particular every three-flow-critical graph, on n ≥ 5 vertices has at most 3n − 7 edges.

There a graph is *Z_3-reduced* if none of its subgraphs on at least two vertices is strongly Z_3-connected; for modulus 3 this is the notion used here. A simple graph is *(3, 6)-sparse* if every set Y of at least three vertices spans at most 3|Y| − 6 edges, and *(3, 6)-tight* if moreover it has exactly 3n − 6 edges.

**Their proof, in short.** Theorem 14: a smallest vertex set spanning too many edges contains a subgraph with exactly 3h − 5 edges on h vertices whose densest part is the whole. Such a subgraph is Z_3-connected by the approximation argument, with the cut condition checked on bonds only. (It also follows from `flow-interval-boundaries-from-trees` with q = 3 and L = 1.) Theorem 25: at 3h − 6 edges the same argument fails only at a bond with 2h − 4 edges whose two shores are trees. If a vertex of degree 5 has boundary 0, changing the error bounds slightly at that vertex removes this case. A vertex of degree 3 with boundary 0 is deleted, every other vertex of degree at most 5 is removed by splitting, and induction applies down to the wheel inside K_5 minus an edge.
