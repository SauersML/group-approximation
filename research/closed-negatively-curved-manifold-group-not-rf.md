---
rg: 2
id: closed-negatively-curved-manifold-group-not-rf
kind: claim
title: "Some closed Riemannian manifold of negative sectional curvature has a fundamental group that is not residually finite"
root: true
distinct_from:
  closed-cat-minus-one-4-manifold-group-not-sofic: that has negative curvature only in the metric sense (locally CAT(-1), piecewise hyperbolic); this asks for a smooth Riemannian metric
  closed-aspherical-hyperbolic-nonsofic-manifolds: that gives closed aspherical manifolds with hyperbolic group and no metric
  non-residually-finite-hyperbolic-group: that asks only for a hyperbolic group
---

OPEN. Exhibit a closed Riemannian manifold with all sectional curvatures negative whose fundamental group is not residually finite,
or prove that there is none. The claim is stated in the direction that the results of autumn 2026 make plausible.

**What is known.**

- There is no example in dimension at most 3 (Hempel, Perelman), and none among locally symmetric spaces (Malcev).
- In the metric sense the answer is known here: a closed 4-manifold with a locally CAT(-1) metric and nonsofic group,
  `closed-cat-minus-one-4-manifold-group-not-sofic`. That rests on a preprint of Sandhu and Thom.
- Searches on 2026-12-15 found no answer to the Riemannian question.

## Attempts

2026-12-15, **smoothing the locally CAT(-1) 4-manifold.** Heuristic only; nothing here is a theorem.

- *Set-up.* The piecewise hyperbolic metric is singular along the 2-complex `K`. At a vertex `v` the link is a 3-sphere with a
  metric in which the link graph of `v` in `K` sits. A natural smoothing replaces a ball around `v` by a metric `dr^2 + f(r)^2 h_r`, where
  `h_r` is a path of smooth metrics on the 3-sphere from the round one to (a smoothing of) the link metric.
- *Exact step where it breaks.* Negative curvature in the directions of the sphere needs `f'(r)^2` to be larger than the
  maximal curvature of `h_r`, and negative curvature in the radial direction makes `f'` increase. So the link metric at the end has to be
  larger than the unit scale by the factor that the worst metric on the path costs. But the edges of the link graph are the angles of
  hyperbolic triangles, so their size is bounded, and in the complex of Sandhu and Thom the lower bound that is proved for cycles
  in all three vertex links is exactly `2 pi` (their Section 4). This leaves no room for the factor.
- *What would revive it.* A piecewise hyperbolic 2-complex with group not residually finite whose vertex links have systole much
  larger than `2 pi`, with a bound for the path of metrics that depends only on the systole. Or a different start: a group that is not
  residually finite and acts convex cocompactly on a complete simply connected manifold of negative curvature.
- *Warning.* For curvature `<= 0` smoothing can be impossible for topological reasons: M. Davis, T. Januszkiewicz and J.-F. Lafont,
  *4-dimensional locally CAT(0)-manifolds with no Riemannian smoothings*, arXiv:1002.4235.

2026-12-16, **the generic Sandhu--Thom group is excluded.** This is a theorem, given their preprint: `sandhu-thom-groups-not-nonpositive-riemannian`.

- *What was tried.* The second revival above: let a nonsofic hyperbolic group act freely on a complete simply connected manifold of negative curvature.
- *Exact step where it breaks.* For almost every choice of the bijections in the construction of Sandhu and Thom, the links of the complex of the nonsofic free factor have first eigenvalue
  above `1/2`. Then every isometric action of that factor on a Hadamard manifold, of any dimension, has a fixed point. So no group that contains it is the group of a complete
  Riemannian manifold of nonpositive curvature, and no smoothing of a 4-manifold built from such a complex can work.
- *Consequence for the method.* A locally CAT(-1) metric on a closed smooth 4-manifold, even with the 3-sphere at infinity, does not give a Riemannian one: `smooth-cat-minus-one-4-manifold-not-riemannian`.
- *What would revive it.* A nonsofic or non-residually-finite hyperbolic group with a proper isometric action on some Hadamard manifold. In the construction of Sandhu and Thom this needs a special choice of the
  bijections, for which some vertex link has first eigenvalue at most `1/2`.
