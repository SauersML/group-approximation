---
rg: 2
id: flow-z3-essentially-fourteen
kind: claim
title: Every 4-edge-connected, essentially 14-edge-connected graph is Z_3-connected
---
**Statement.** A graph is *essentially k-edge-connected* if deleting fewer than k edges never leaves two components that both contain an edge. Every finite 4-edge-connected, essentially 14-edge-connected graph is Z_3-connected.

**The printed question.** Jiaao Li and Xinyuan Li, *Nowhere-zero 3-flows in graphs with forbidden edge-cuts*, https://arxiv.org/abs/2609.08377v1 (8 September 2026, the only version on 2026-12-16), page 16:

> Problem 4.1. Is it true that there exists a constant k such that every 4-edge-connected essentially k-edge-connected graph is Z_3-connected ?

**The constant 14 is not ours.** H.-J. Lai and J. Li, *Packing spanning trees in highly essentially connected graphs*, Discrete Math. 342 (2019), 1-9, quoted as Theorem 1.2 in https://arxiv.org/abs/2208.12922 , proved: if k+1 ≤ m ≤ 2k−1 and h ≥ m²/(m−k) − 2, then every m-edge-connected, essentially h-edge-connected graph has k edge-disjoint spanning trees. For m = 4 and k = 3 this is h ≥ 14. With Jafari's theorem, see below, this gives the statement above, with the same number. (Found by nov-2 on 2026-12-16, after this page was written. The paper of Lai and Li itself was not opened.)

**For graphs without vertices of degree 4 the number is 11, by Wu and Peng.** Peiwei Wu and Qian Peng, *Three-flows with restrictions on bonds of orders eight, nine and ten*, Zenodo, 12 December 2026, https://doi.org/10.5281/zenodo.25119432, Theorem 1: a 4-edge-connected graph with no essential bond of order 8, 9 or 10 has a nowhere-zero 3-flow, and it realizes every boundary modulo 3 that sums to zero on the shores of all 4-edge cuts. A bond is *essential* if both shores have at least two vertices. Let a 4-edge-connected graph be essentially 11-edge-connected and without vertices of degree 4. A cut with four edges would be a bond that is not essential, so it would cut off one vertex of degree 4. So there is no such cut, their condition on the boundary is empty, and the graph is Z_3-connected. So for these graphs their paper gives 11, four days before this page. If there are vertices of degree 4, their theorem says nothing about boundaries that are not zero there. Their paper is a preprint and not refereed. Two AI readers of the project went through the proof of Theorem 1 line by line and found no gap; one of them also read the proofs of Theorem 2 and of the density bound. No human expert has checked them for us. What was read and what was not: [report](../research-reviews/flow-wu-peng-three-flows-paper-read.md).

**The yes is not ours.** On the same page they write that the problem would have an affirmative answer if every graph with three edge-disjoint spanning trees were Z_3-connected. Jafari proved that in October 2026 (https://arxiv.org/abs/2610.07034v4 , Theorem 8 with q = 3). These two together settle the question, although we found no paper that says so. What is added here is only a direct proof for k = 14. There are 4-edge-connected, essentially 6-edge-connected graphs that are not Z_3-connected (Hasanvand, cited there), so the best constant lies between 7 and 14.

**Searches of 2026-12-16.** A first search (arXiv, Zenodo and the web, for papers that cite Li and Li or Jafari since October) found one citing paper, Naserasr, https://arxiv.org/abs/2611.08862 , which does not treat this question. It missed the paper of Wu and Peng, which cites both. Their paper does not mention Problem 4.1.
