---
rg: 2
id: yes-no-games-without-3-sun-split-k4-are-tame
kind: claim
title: A yes/no game can need infinite entanglement only if its graph has the 3-sun or K_4 with one subdivided edge as a minor; the gem and the domino are tame
distinct_from:
  yes-no-games-tame-without-gem-domino-split-k4: that excludes the gem and the domino; here both are shown to be tame, and the larger 3-sun takes their place.
  yes-no-games-without-k4-gem-domino-minor-are-tame: that has formulas for the value on a smaller class of graphs; this has a larger class and no formula.
  two-pair-laws-of-symmetries-have-matrix-models: that is the statement on three operators from which this is glued together.
---

**In plain words.** A referee asks two players yes/no questions, two at a time. Draw a dot for each question and a line for each pair that is asked together. If the drawing can be cut into triangles that hang together like a chain, or like several chains tied together at common lines, then infinitely much entanglement is never better than finite amounts by a margin, whatever the payments are.

Yes/no games, tame graphs, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`. The *3-sun* is a triangle with one further triangle glued to each of its three sides; it has 6 vertices and 9 edges. `K_4'` is `K_4` with one edge replaced by a path of length 2; it has 5 vertices and 7 edges.

## Statement

1. Every graph that has neither the 3-sun nor `K_4'` as a minor is tame.
2. Let `H` be a graph that has neither `K_4` nor the 3-sun as a minor. For all symmetries `X_i` (`i` a vertex of `H`) in a von Neumann algebra with a faithful normal tracial state `τ` there are symmetries `X'_i` in an ultrapower `R^ω` of the hyperfinite II_1 factor with

       τ(X'_i) = τ(X_i) for all vertices i,   τ(X'_iX'_j) = τ(X_iX_j) for all edges ij.

**Examples.** The gem (a 5-cycle with two chords from one vertex), the domino (a 6-cycle with a long chord), every fan (a path and one more vertex joined to all of it), every ladder (two paths of the same length, with rungs) are tame. On long fans and ladders many independent currents can flow, so this goes beyond the earlier proofs with a single current.

**Consequences.**
- Each graph on the finite list of forbidden minors for tameness has the 3-sun or `K_4'` as a minor.
- A game with five questions in which infinite entanglement is better must have `K_4'` as a subgraph of its graph of nonzero couplings. The 3-sun has six vertices.

**What is used.** `two-pair-laws-of-symmetries-have-matrix-models`; for graphs that contain `K_4`, the theorem of M. Gao, T. Yu and L. Zhi (arXiv:2612.09484) that four questions never need infinity.

**First open cases.** Is the 3-sun tame? Is `K_4'`? On the 3-sun only games with three frustrated outer triangles are open (`yes-no-games-on-the-3-sun-and-frustration`). It would be enough to copy the dimensions of three subspaces that meet pairwise at one angle each (`three-subspaces-with-one-angle-per-pair`).

**Limit of the method.** The triangles are glued along at most two sides each. By a computation of the referee, up to 7 vertices the 2-connected graphs that can be treated in this way are exactly those with neither `K_4` nor the 3-sun as a minor.

**Status of novelty.** Searches on 2026-12-16 (web, arXiv and this repository) found no earlier version. MathSciNet and zbMATH were not checked.
