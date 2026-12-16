---
rg: 2
id: near-critical-voronoi-percolation-is-universal
kind: claim
title: "If Cardy's formula holds for planar Voronoi percolation, then near the critical density its crossings, for fixed random cells, have the same limit law as those on the triangular lattice (OpenAI)"
---

**ESTABLISHED (literature import)** by `near-critical-voronoi-percolation-is-universal-citation`. The result is OpenAI's, not ours.

**Models.** Take a Poisson process of intensity `e^(-2)` in the plane and its Voronoi cells. Each cell has an independent uniform number `U` in `[0, 1]` and is black at density `p` when `U <= p`. The second model is the same with the hexagonal cells of the triangular lattice of mesh `e`, which are not random.

**Assumption (Cardy's formula).** For every bounded Jordan domain with four marked boundary points `a, b, c, d` in counterclockwise order, the probability, over points and colours at density 1/2, that black cells join the arcs `ab` and `cd` inside the domain tends, as `e` tends to 0, to the integral of `(u(1-u))^(-2/3)` from 0 to `x` divided by the integral from 0 to 1. Here a conformal map to the upper half-plane sends `a, b, c, d` to `0, x, 1, infinity`.

**Thresholds.** In each model let `1/r` be the mean number of cells whose change of colour changes whether the unit square is crossed from left to right at density 1/2. For a domain `Q` with four marked points let `t(Q)` be the infimum of all real `s` for which `Q` is crossed at density `1/2 + s r`, cut off at 0 and 1. Consider all numbers `t(Q)` together, for the countably many `Q` with simple rational polygons as boundary and rational marked points.

**Theorem.** Under the assumption, `r` tends to 0 in both models. For the triangular lattice the joint law of the thresholds converges to a law `nu`. For Voronoi percolation the conditional law of the thresholds, given the points of the Poisson process, converges to the same `nu`, in probability over the points.

**The scale.** [*A Pivotal Amplitude for Voronoi Percolation from Cardy's Formula*](https://github.com/openai/math/tree/main/preprints/A-Pivotal-Amplitude-for-Voronoi-Percolation-from-Cardys-Formula-October-5-2026), 5 October 2026: under the same assumption, `e^(3/4)/r` tends to a constant in `(0, infinity)` for Voronoi percolation.

**What it does not say.** Both theorems are stated under the assumption, which is not proved in these two papers. The value of the constant is not given.

Source: OpenAI, *From critical crossings to quenched near-critical universality in Voronoi percolation*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/From-critical-crossings-to-quenched-near-critical-universality-in-Voronoi-percolation-October-5-2026
