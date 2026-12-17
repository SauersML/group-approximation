---
rg: 2
id: borders-of-nearest-drop-colouring-are-fractal-citation
kind: route
title: "Basdevant, Blanc, Curien, Singh: discs stay in one colour with positive probability at every scale, connected pieces of the border that wiggle at every scale have dimension above 1, and slicing gives more than d-1"
target: borders-of-nearest-drop-colouring-are-fractal
requires: []
---

**By citation.** Checked 17 December 2026.

- A.-L. Basdevant, G. Blanc, N. Curien, A. Singh, *Fractal properties of the frontier in Poissonian coloring*, ALEA 20 (2023), 1565-1586, [arXiv:2302.07254](https://arxiv.org/abs/2302.07254), version 2 of 27 November 2023, **Theorem 1.1**. We read the statement, the introduction and the proof of the key Lemma 2.1; we did not check the rest of the proof line by line.
- Lebesgue measure zero: J. Preater, *A species of voter model driven by immigration*, Statist. Probab. Lett. 79 (2009), 2131-2137, Theorem 2, as quoted there. We did not open Preater's paper.

**Idea of the proof.**
- *Upper bound.* If the disc of radius `r` around `x` contains no seed, then with probability at least `p > 0` the disc of radius `r/6` ends up in one colour. The event depends only on the drops in the ring between the two discs, so different scales are independent. A point of the border fails at every scale, and this gives dimension smaller than `d`.
- *Lower bound.* The border separates the two seeds, so it contains connected pieces of positive size. At every scale and place such a piece has a positive chance of making a detour. The authors extend the method of Aizenman and Burchard from random curves to random connected closed sets and get dimension larger than 1 for every such piece. In the plane this is the claim; for `d > 2` they cut the cube with parallel planes and get dimension larger than `d - 1` (Theorem 3.2 and Proposition 3.8).
