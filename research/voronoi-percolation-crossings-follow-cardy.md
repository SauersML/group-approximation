---
rg: 2
id: voronoi-percolation-crossings-follow-cardy
kind: claim
title: "Crossing probabilities of critical planar Poisson-Voronoi percolation in Jordan domains, averaged over points and colours, tend to Cardy's formula (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Cardy’s formula for critical Poisson–Voronoi percolation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Cardys-formula-for-critical-Poisson-Voronoi-percolation-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Take a Poisson point process of intensity `ε^{-2}` in the plane and colour the Voronoi cell of each point black or white with probability `1/2`, independently. Let `D` be a bounded Jordan domain with four different boundary points `a, b, c, d` in counterclockwise order. Consider the event that the black cells contain a connected set in the closure of `D` that joins the boundary arc from `a` to `b` with the arc from `c` to `d`. As `ε -> 0`, its probability over points and colours together tends to

    F(x) = (∫_0^x (u(1-u))^{-2/3} du) / (∫_0^1 (u(1-u))^{-2/3} du),

where `x` is the image of `b` under the conformal map from `D` to the upper half-plane that sends `a, c, d` to `0, 1, ∞`.

**The question it answers.** The part on crossing probabilities of Schramm's Problem 2.12, the conformal invariance of critical Voronoi percolation. The formula is Cardy's; Smirnov proved it for site percolation on the triangular lattice. That the critical probability is `1/2` is due to Bollobás and Riordan, and bounds for crossings uniform in the scale to Tassion.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The limit of the whole interface, and the limit for a fixed typical set of points in every Jordan domain: the paper says that it does not assert them. For a fixed rectangle it has the second as Corollary 1.2, in mean square, by a variance bound of Vanneuville. For the crossing thresholds of rational polygonal quadrilaterals near the critical point a later paper has, according to its abstract, a limit law given the points: OpenAI, [*From critical crossings to quenched near-critical universality in Voronoi percolation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/From-critical-crossings-to-quenched-near-critical-universality-in-Voronoi-percolation-October-5-2026/critical-crossings-quenched-near-critical-universality-voronoi-percolation.pdf), 5 October 2026.
