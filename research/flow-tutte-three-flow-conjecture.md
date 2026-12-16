---
rg: 2
id: flow-tutte-three-flow-conjecture
kind: claim
root: true
title: Every 4-edge-connected graph has a nowhere-zero 3-flow
---
**Statement (Tutte).** Every finite 4-edge-connected graph has an integer flow with values in {±1, ±2}; equivalently, an orientation in which outdegree and indegree agree modulo 3 at every vertex.

**Status, checked 2026-12-15: open.** It is known for 6-edge-connected graphs (Lovász, Thomassen, Wu, Zhang 2013), and it suffices to prove it for 5-edge-connected graphs (Kochol 2001).

**What the graph has.** `flow-z3-connected-sparse-five-bonds` and `flow-three-flow-essentially-eleven` settle two classes that contain infinitely many graphs with arbitrarily many 5-edge cuts. The remaining difficulty is graphs in which many degree-5 vertices are adjacent to each other, such as 5-regular graphs.
