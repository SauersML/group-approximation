---
rg: 2
id: brownian-approach-directions-sphere-or-hemisphere
kind: claim
root: true
title: "In every open set of dimension at least 3, Brownian motion comes to its exit point from the directions of a full sphere or of exactly a half-sphere, almost surely"
---

**OPEN, as far as we could find.** This is Problem 1 in K. Burdzy's list *My Favorite Open Problems*, https://sites.math.washington.edu/~burdzy/open.pdf, a version in probability of McMillan's theorem for higher dimensions. Burdzy adds that others may have proposed the problems of the list independently. This page records the question and a literature check of 16 December 2026. It contains no mathematics of ours.

## In plain words

A particle moves at random inside a region until it hits the edge. Stand at the point where it hits and look back: from which directions did it come in the last moments? At a smooth edge from all directions of a half-space. At a very rough edge it may wind around the point and come from everywhere. Is there really nothing between these two?

## Precise statement

Let `X_t` be Brownian motion in `R^d` from the origin, `D` an open set that contains the origin, and `τ` the time at which `X` leaves `D`. Let `A` be the set of all limit points of `(X_t - X_τ)/|X_t - X_τ|` as `t` increases to `τ`. **Question.** *Is it true for every `d > 2` and every open `D` in `R^d` that `A` is almost surely either the whole sphere or a half-sphere?*

## What is known

- **In the plane the answer is yes:** `A` is almost surely a circle or a half-circle (Burdzy 1990, as quoted in the list). In some domains both happen with positive probability.
- **McMillan's theorem** is about simply connected domains in the plane: at almost every boundary point, seen from inside, the domain either contains a cone that is almost a half-plane, or it winds around the point in both directions.
- **Cones in higher dimensions:** by a search excerpt from https://arxiv.org/abs/2607.16457 (July 2026), the part of McMillan's theorem about cone points has a version in higher dimensions, due to M. Akman, J. Azzam and M. Mourgoglou.
- **What does not carry over:** T. Wolff's examples in dimension 3. There the exit points can miss every Lipschitz graph, by a search excerpt from https://arxiv.org/abs/1605.07291. So a proof cannot go through smooth pieces of the edge in the same way as in the plane.

*How this was checked:* the list itself, Problem 1, and one web search on 16 December 2026, read in excerpts. The list is not dated and cites work up to 2009, so the question may have been settled since without our finding it. None of the papers was read in full.

## Attempts

- None. Nobody here works on it.
