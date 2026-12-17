---
rg: 2
id: synchronous-reflected-brownian-motions-corners
kind: claim
title: "In every bounded planar domain with piecewise C^2 boundary and no cusps, two reflected Brownian motions driven by the same noise come together, and faster than every exponential if there is a corner"
---

**In plain words.** Two particles in a flat room feel the same random pushes, so their difference changes only when one of them touches a wall. In a room with smooth walls [they always come together](synchronous-reflected-brownian-motions-converge.md), at [an exponential rate](synchronous-reflected-brownian-motions-exact-rate.md). What if the walls have corners? They still come together, and one corner anywhere is enough to make it faster than every exponential. It may point inwards or outwards, and the room may have any number of pillars.

## Statement

`D` is a bounded connected open set in the plane. Its boundary consists of finitely many disjoint simple closed curves, each made of finitely many arcs that are `C^2` up to their ends. The interior angle `θ` at each end lies in `(0,2π)`; `θ = π` is allowed, as in a stadium, where the curvature jumps. `X` and `Y` are reflected Brownian motions in `D` (normal reflection) driven by the same Brownian motion, started at two different points that are not corners, that is, not points with an angle other than `π`.

**Theorem.**

(a) Almost surely `|X_t - Y_t| → 0`, exponentially fast.

(b) If at least one angle is not `π`, then almost surely `(1/t) log|X_t - Y_t| → -∞`, with `log 0 = -∞`.

## What is due to others

* **Polygons, and the mechanism at a corner.** K. Burdzy and Z.-Q. Chen, *Coalescence of synchronous couplings*, Probab. Theory Related Fields 123 (2002), 553-578 ([free copy](https://digital.lib.washington.edu/researchworks/items/d67c381d-e4ee-47a7-a309-3b5c42a363a7)), proved `|X_t - Y_t| → 0` for polygons with any number of holes, and for domains between the graphs of two Lipschitz functions with constants below 1, which may have curved sides. Their Lemma 3.4 already contains what drives the proof here: near a vertex the path moves through the scales like a random walk, a fixed share of its steps each shrink the distance by the factor `|cos θ|`, and with high probability the two stay much closer to each other than to the vertex. They state convergence and give no speed, but say that the rate of `E|X_t - Y_t|` might be of interest; for polygons their argument seems to give (b) with little extra work.
* **One runs after the other.** That the two processes get close at some time is proved here by letting one of them follow the path of the other. This is how Burdzy and Chen prove it for polygons (Lemma 3.3 of the same paper), with a shortest line at the start and small changes that avoid the vertices pointing into the room, as here. It is also the idea of Lemma 3.1 of Burdzy, Chen and P. Jones, Illinois J. Math. 50 (2006), 189-268, [arXiv:math/0501486](https://arxiv.org/abs/math/0501486), for smooth domains. What is different here is only the end: we start from a pair at the smallest possible distance, and this makes the proof short and lets it cover curved sides with corners.
* **The exponent.** The question for smooth domains and the exponent `Λ(D)` are due to Burdzy, Chen and Jones. They also remark (Section 2) that for a smooth domain with "approximate" corners the double integral in `Λ(D)` is very large. Part (b) is what this suggests for true corners.
* That one particle may meet the other exactly, for instance in a square, was noted by M. Cranston and Y. Le Jan (Ann. Inst. H. Poincaré Probab. Statist. 25 (1989), 99-107). As Burdzy and Chen report, they noted it for every domain whose boundary contains two perpendicular line segments.

What is added here: curved sides with corners of every angle except `0` and `2π`, with any number of holes; the speed in (b); and domains such as the stadium, where only the curvature jumps.

## Why it works

Near a corner a path runs from one side to the other at every scale, and each such passage multiplies the distance of the two particles by about `|cos θ|`, which is less than 1. There are infinitely many scales, so the expected loss is infinite. The only danger is a time when both particles are as near to the corner as to each other; at a corner that points into the room they can then be driven apart. But from such a position they leave the corner together after a random number of attempts with a geometric tail, so this costs a bounded factor only.

## What is still open

1. Cusps: angles `0` and `2π`, for example a wall that is a slit.
2. Boundaries that are rough at every point, such as general Lipschitz domains. There the boundary is as rough as the distance of the two particles at every scale.

**Status (2026-12-17).** Proof by an AI agent. Sections 0 to 3 of the proof, that is part (b), were refereed line by line by another AI agent, who had no part in them: "correct", with one sentence of the introduction to be narrowed and four missing sentences, which are added here. Section 4, that is part (a) for rooms without corners, was written after this report and then read by the same referee: "correct". No reader outside the team yet.

A search by a different AI agent on 17 December 2026 found no earlier proof of (a) or (b) for curved sides with corners: 11 web searches in five languages, 8 word queries in zbMATH (3 of them gave no answer), the titles of the papers listed as citing Burdzy, Chen and Jones (24), Burdzy and Chen (24) and the 1990 paper of Cranston and Le Jan (22), 3 DataCite queries, seven abstracts, and arXiv's own search (15 titles on reflected Brownian motion with coalescence, synchronous, Lyapunov or stochastic flow, and the titles of 91 papers by Burdzy). That agent and the author of the proof also read the parts of the paper of 2002 that are named above. Not searched: MathSciNet, HAL, MathOverflow. Not opened: Burdzy's chapter "Synchronous and Mirror Couplings" (Saint-Flour lecture notes, 2014), where a remark on this is most likely, the 1990 paper of Cranston and Le Jan, and the thesis of S. Andres.
