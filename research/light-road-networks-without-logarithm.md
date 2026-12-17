---
rg: 2
id: light-road-networks-without-logarithm
kind: claim
title: "In every dimension d >= 3, roads with junctions that keep every detour below a fraction eps need at most C eps^(-d/2) times the length of the shortest spanning tree, with no logarithm"
---

**Status, 17 December 2026: open claim.** A written proof exists; nobody but its author, an AI agent, has read it in full. The text is `research/artifacts/drafts-1217/light-road-networks-without-logarithm-draft.md`. A second agent has checked an outline of the new part and found no gap in it. This page becomes a theorem only when somebody who did not work on it has read every line. We have not yet searched for an earlier answer to the sharp form.

## Statement

A **network** on a finite set `P ⊂ R^d` is a finite union of segments that contains `P`; junctions are allowed anywhere. `MST(P)` is the length of a shortest spanning tree.

**Claim.** For every `d ≥ 3` there is a constant `C` such that for all `0 < ε ≤ 1/2` every finite set `P ⊂ R^d` with at least two points has a network of length at most

`C ε^(-d/2) · MST(P)`

in which any two points `a, b` of `P` are joined by a way of length at most `(1+ε)|ab|`.

**Who asked.** This is Question 1 of S. Bhore and C. D. Tóth, *Light Euclidean Steiner spanners in the plane* (SoCG 2021, arXiv:2012.02216), for `d ≥ 3`. They proved the case `d = 2`. The power `d/2` cannot be improved, by their lower bound (*On Euclidean Steiner (1+ε)-spanners*, STACS 2021, arXiv:2010.02908). The bound with an extra factor `log(1/ε)` is `light-road-networks-in-every-dimension`, on whose proof this one is built.

## Why the logarithm goes away

In the older proof the logarithm came only from crowded places: balls of size `D` in which the tree is much longer than `D`. There, roads were counted for every direction and every tube that contains a point. But a tube needs a road only if it contains **two** points at distance about `D`.

1. In each crowded ball, choose a part `E` of the points that is spread out as evenly as a `(d-1)`-dimensional set would be, and as large as possible. A greedy choice does it. The number of tubes with two points is then at most the number of points of `E` times the number of directions, times a factor `H ≤ C` that says how many of the directions are really used.
2. So the cost of the ball can be written as a function on the tree that is at most `2H` everywhere.
3. Such functions for two different scales `D_1 < D_2` overlap little: the overlap is at most `C (D_1/D_2)^(d-2)` of the smaller one, because the points chosen for `D_2` are spread out inside the balls of size `D_1`. For `d ≥ 3` this is a geometric series.
4. By the inequality of Cauchy and Schwarz, all scales in one block together cost at most a constant times the length of the tree in crowded balls. Before, one had this for each scale separately.
5. This length is paid by comparing shortest networks through finer and coarser nets, once for each block of scales. The sum over blocks telescopes.

## Attempts

* *The opposite direction.* We first looked for sets that force more than `ε^(-d/2)`, above all for `d = 3`, where a rough calculation suggested a factor `log log(1/ε)`: a curve whose bends at the scale `2^(-j)` have size about `j^(-1/2)`, thickened and filled at the end. It breaks at this step: the rough calculation counts all tubes of the right position and direction as different. In this example most pairs of points share their tube with many other pairs, about `(D/ρ)^2` of them, where `ρ` is the thickness. So only the scales near `ρ` cost anything. Following this up gave the proof above.
* *A bounded function of the density of the tree.* Not pursued.
