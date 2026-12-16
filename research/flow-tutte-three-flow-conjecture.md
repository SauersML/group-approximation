---
rg: 2
id: flow-tutte-three-flow-conjecture
kind: claim
root: true
title: Every 4-edge-connected graph has a nowhere-zero 3-flow
---
**Statement (Tutte).** Every finite 4-edge-connected graph has an integer flow with values in {±1, ±2}; equivalently, an orientation in which outdegree and indegree agree modulo 3 at every vertex.

**Status, checked 2026-12-15: open.** It is known for 6-edge-connected graphs (Lovász, Thomassen, Wu, Zhang 2013), and it suffices to prove it for 5-edge-connected graphs (Kochol 2001).

**The closest result in print that we know.** Peiwei Wu and Qian Peng, *Three-flows with restrictions on bonds of orders eight, nine and ten*, Zenodo, 12 December 2026, https://doi.org/10.5281/zenodo.25119432, Theorem 1: a 4-edge-connected graph with no essential bond of order 8, 9 or 10 has a nowhere-zero 3-flow, and it realizes every boundary modulo 3 that sums to zero on the shores of all 4-edge cuts. A bond is *essential* if both shores have at least two vertices. Their paper is a preprint and not refereed. Two AI readers of the project went through the proof of Theorem 1 line by line and found no gap; one of them also read the proofs of Theorem 2 and of the density bound. No human expert has checked them for us. What was read and what was not: [report](../research-reviews/flow-wu-peng-three-flows-paper-read.md).

**What the graph has.** `flow-z3-connected-thirteen` and `flow-three-flow-essentially-eleven` (both largely contained in the paper of Wu and Peng) settle two classes that contain graphs with arbitrarily many 5-edge cuts. The cases that remain include graphs in which many degree-5 vertices are adjacent to each other, such as 5-regular graphs. `flow-fractional-tree-method-limit` shows that the cut condition behind the method fails on large simple ones that are 4-connected and triangle-free.

## Attempts

1. **Three spanning trees and counting** (`flow-z3-connected-thirteen`, `flow-three-flow-essentially-eleven`, `flow-z3-connected-sparse-five-bonds`). *Breaks at:* quotients in which vertices of degree 5 are adjacent to vertices of degree 5, 6 or 7. A 5-regular graph has 5n/2 edges and the count needs about 3n.
2. **From essentially 11-edge-connected down to 5-edge-connected.** *Breaks at:* essentially 10. The degree condition then allows bipartite graphs with degrees 5 and 7, of average degree 35/6 < 6. Counting edges alone then no longer gives three trees, so no attempt was made to shave the constant.
3. **Other weights, also using that outflows of a flow are divisible by 3.** *Breaks at:* `flow-fractional-tree-method-limit`, item 5, for 5-regular graphs with girth at least 8 and no small cut between two cycles; item 4 for prescribed boundaries.
4. **A better approximation lemma for all targets.** *Impossible:* `flow-approximation-exact-criterion`. For arguments that reach every real target, 5-regular graphs give at least 10n/(3n + 2), near 10/3.
5. **Reduction to bipartite graphs.** In a 5-regular bipartite graph a perfect matching gives a 3-flow at once. *Breaks at:* general degrees. Replacing vertices by large bipartite Z_3-connected pieces seems to turn the general conjecture into the bipartite one (idea only, not written out), so nothing is gained.

*What would revive it:* a use of the zero boundary at every vertex. Jafari's Lemma 27 (arXiv 2610.07034v4) uses it at one vertex and gains one edge in the count.
