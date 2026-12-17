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

* K. Burdzy and Z.-Q. Chen (Probab. Theory Related Fields 123 (2002), 553-578) proved `|X_t - Y_t| → 0` for polygons, and for domains between the graphs of two Lipschitz functions with constants below 1. We know this paper only from its abstract.
* The question for smooth domains and the exponent `Λ(D)` are due to Burdzy, Chen and P. Jones (Illinois J. Math. 50 (2006), 189-268, [arXiv:math/0501486](https://arxiv.org/abs/math/0501486)). Their Lemma 3.1, that the two processes get close at some time, is proved by letting one run after the other. The proof here keeps this idea and adds a shortest path and compactness, which makes it short and lets it work with corners.
* That one particle may meet the other exactly, for instance in a square, was noted by M. Cranston and Y. Le Jan (Ann. Inst. H. Poincaré Probab. Statist. 25 (1989), 99-107).

## Why it works

Near a corner a path runs from one side to the other at every scale, and each such passage multiplies the distance of the two particles by about `|cos θ|`, which is less than 1. There are infinitely many scales, so the expected loss is infinite. The only danger is a time when both particles are as near to the corner as to each other; at a corner that points into the room they can then be driven apart. But from such a position they leave the corner together after a random number of attempts with a geometric tail, so this costs a bounded factor only.

## What is still open

1. Cusps: angles `0` and `2π`, for example a wall that is a slit.
2. Boundaries that are rough at every point, such as general Lipschitz domains. There the boundary is as rough as the distance of the two particles at every scale.

**Status (2026-12-17).** Proof by an AI agent. Sections 0 to 3 of the proof, that is part (b), were refereed line by line by another AI agent, who had no part in them: "correct", with one sentence of the introduction to be narrowed and four missing sentences, which are added here. Section 4, that is part (a) for rooms without corners, was written after this report and then read by the same referee: "correct". No reader outside the team yet. Nobody has searched properly for earlier results; one web search by the author showed only the paper of 2002.
