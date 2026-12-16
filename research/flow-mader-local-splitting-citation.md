---
rg: 2
id: flow-mader-local-splitting-citation
kind: route
title: Import of Mader's splitting theorem in the degree-4 form quoted by Li and Li
target: flow-mader-local-splitting
requires: []
---
**By citation.** W. Mader, *A reduction method for edge-connectivity in graphs*, Ann. Discrete Math. 3 (1978), 145–164. The 1978 paper itself was not opened. The form used is Theorem A.3 of J. Li and X. Li, *Nowhere-zero 3-flows in graphs with forbidden edge-cuts*, https://arxiv.org/abs/2609.08377v1 , read on 2026-12-15. There graphs are finite and loopless and may have parallel edges. Verbatim:

> Theorem A.3 (Mader [11]). Let s be a nonseparating vertex of degree 4 in a graph G, and assume that s has at least two distinct neighbors. There is a complete lifting at s that preserves λ_G(x, y) for every two distinct vertices x, y ≠ s.

A *complete lifting* at a vertex of degree 4 consists of two liftings (delete sx and sy, add xy) followed by deletion of the isolated vertex. A vertex s is *nonseparating* if G − s is connected.

**Why the usual form gives this.** Mader's theorem gives one lifting at a non-separating vertex of degree at least 4 with two distinct neighbours that preserves all local edge-connectivities between the other vertices. After it s has degree 2, and replacing the path x–s–y by an edge xy changes no local edge-connectivity between vertices other than s.
