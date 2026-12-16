---
rg: 2
id: first-passage-limit-shape-is-strictly-convex
kind: claim
title: "In first-passage percolation on the square lattice with independent exponential edge weights of equal rate the limit shape is strictly convex and its boundary is continuously differentiable (OpenAI)"
---
**ESTABLISHED (literature import)** by `first-passage-limit-shape-is-strictly-convex-via-openai`. The theorem is due to
OpenAI, [*Strict convexity and differentiability of the planar exponential first-passage limit shape*](https://github.com/openai/math/tree/main/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026), 24 September 2026.

**In plain words.** A fluid spreads from one point through a grid of streets, and each street takes a random time. Seen from far away, the wet region after a long time has a definite shape. Can this shape have flat sides or corners? For exponential times on the square grid it has neither.

**Statement.** Give the edges of `Z^2` independent weights with the exponential law of a fixed rate, and let `T(x, y)` be the smallest total weight of a path from `x` to `y`. Let `m` be the norm on `R^2` with `T(0, [t v])/t -> m(v)` almost surely, for each `v`. Then the unit ball of `m` is strictly convex, and `m` is differentiable at every point except `0`; so the boundary of the unit ball is a `C^1` curve with one supporting line at each point.

The differentiability also holds if the weights have a Gamma law of any fixed shape and rate.

**History, as told in the paper.** The model is by Hammersley and Welsh; that a limit shape exists goes back to Richardson and to Cox and Durrett. For some other laws there are flat edges: Marchand found them for weights whose smallest value is positive and has a large enough probability, after Durrett and Liggett in a related model, and Auffinger and Damron proved differentiability at their ends. Lalley gave conditions that would imply strict convexity.
Newman, Licea and Newman, and Damron and Hanson had derived properties of shortest paths from assumptions of this kind on the shape. For exponential weights the assumptions of Damron and Hanson are now proved: for each fixed direction there is almost surely exactly one infinite shortest path in this direction from each point, and any two of them meet and stay together from then on (Corollary 17.1).

**What it gives us.** No page here depends on it yet. That there are no shortest paths that are infinite in both directions is in `planar-first-passage-has-no-bigeodesics`, for more general weights and without a statement on the shape.

**Not said.** The shape is not computed, and no lower bound for its curvature is given. Strict convexity is proved only for exponential weights, and neither statement is proved for general weights or in higher dimensions.
