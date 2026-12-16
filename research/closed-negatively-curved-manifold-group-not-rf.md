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
  `closed-cat-minus-one-4-manifold-group-not-sofic`. The same in every dimension `n >= 4`, by closed smooth manifolds with a sphere at infinity: `closed-cat-minus-one-n-manifold-group-not-sofic`. That rests on a preprint of Sandhu and Thom.
- Strict hyperbolization cannot give an example. The manifolds of Charney and Davis, and Ontaneda's Riemannian version of them (curvature pinched near `-1`), have virtually special groups, which are linear over the integers and residually finite:
  J.-F. Lafont and L. Ruffoni, arXiv:2206.03620. In the relative version the group is residually finite if the groups of the boundary components are: Lafont and Ruffoni, arXiv:2304.14946, Theorem B. So this method can carry an example
  along but not create one.
- An example in dimension `n` gives examples in all higher dimensions. A closed negatively curved `M` is totally geodesic in a closed negatively curved manifold of dimension `n + 1`, its hyperbolized mapping torus (arXiv:2304.14946, remark on
  smoothness in the section on residually finite groups, after T. Nguyen Phan).
- A locally CAT(-1) metric is not enough, and larger vertex links do not help: `smooth-cat-minus-one-4-manifold-not-riemannian`, `large-links-do-not-give-riemannian-metrics`.
- Searches on 2026-12-15 and 2026-12-16 found no answer to the Riemannian question.

## Attempts

2026-12-15, **smoothing the locally CAT(-1) 4-manifold.** Heuristic only; nothing here is a theorem.

- *Set-up.* The piecewise hyperbolic metric is singular along the 2-skeleton of the 4-manifold, which contains the 2-complex `K`. At a vertex `v` the link is a 3-sphere with a
  metric in which the link graph of `v` in `K` sits. A natural smoothing replaces a ball around `v` by a metric `dr^2 + f(r)^2 h_r`, where
  `h_r` is a path of smooth metrics on the 3-sphere from the round one to (a smoothing of) the link metric.
- *Exact step where it breaks.* Negative curvature in the directions of the sphere needs `f'(r)^2` to be larger than the
  maximal curvature of `h_r`, and negative curvature in the radial direction makes `f'` increase. So the link metric at the end has to be
  larger than the unit scale by the factor that the worst metric on the path costs. But the edges of the link graph are the angles of
  hyperbolic triangles, so their size is bounded, and in the complex of Sandhu and Thom the lower bound that is proved for cycles
  in all three vertex links is exactly `2 pi` (their Section 4). This leaves no room for the factor.
- *What would revive it.* Not longer closed geodesics in the links alone, as this page said on 2026-12-15: by `large-links-do-not-give-riemannian-metrics` no bound on their length is enough. A complex with long closed geodesics and some first eigenvalue at most `1/2` is not
  excluded. Or a different start: a group that is not
  residually finite and acts convex cocompactly on a complete simply connected manifold of negative curvature.
- *Warning.* For curvature `<= 0` smoothing can be impossible for topological reasons: M. Davis, T. Januszkiewicz and J.-F. Lafont,
  *4-dimensional locally CAT(0)-manifolds with no Riemannian smoothings*, arXiv:1002.4235.

2026-12-16, **the generic Sandhu--Thom group is excluded.** This is a theorem, given their preprint: `sandhu-thom-groups-not-nonpositive-riemannian`.

- *What was tried.* The different start named above: let a nonsofic hyperbolic group act freely on a complete simply connected manifold of negative curvature.
- *Exact step where it breaks.* For almost every choice of the bijections in the construction of Sandhu and Thom, the links of the complex of the nonsofic free factor have first eigenvalue
  above `1/2`. Then every isometric action of that factor on a Hadamard manifold, of any dimension, has a fixed point. So no group that contains it is the group of a complete
  Riemannian manifold of nonpositive curvature, and no smoothing of a 4-manifold built from such a complex can work.
- *Consequence for the method.* A locally CAT(-1) metric on a closed smooth 4-manifold, even with the 3-sphere at infinity, does not give a Riemannian one: `smooth-cat-minus-one-4-manifold-not-riemannian`.
- *What would revive it.* A nonsofic or non-residually-finite hyperbolic group with a proper isometric action on some Hadamard manifold. In the construction of Sandhu and Thom this needs a special choice of the
  bijections, for which some vertex link has first eigenvalue at most `1/2`.

2026-12-16, **doubling a manifold along a wall.** An idea with a gap, not a theorem.

- *Algebra, known.* Let `M` be a closed negatively curved manifold with residually finite group `Gamma`, and `F` a malnormal quasiconvex free subgroup. The double `Gamma *_F Gamma` is hyperbolic (Bestvina and Feighn), and it is residually finite only if `F` is
  separable in `Gamma` (Long and Niblo). For a uniform lattice in `Sp(n,1)`, `n >= 2`, or `F_4^(-20)` with the congruence subgroup property no such `F` of rank at least 2 is separable. Reason: the lattice is arithmetic, and the Zariski closure of `F` is reductive with a nontrivial semisimple part `R`.
  By strong approximation the profinite closure of `F` contains an arithmetic subgroup of `R`. That is a cocompact lattice of cohomological dimension at least 2, so it does not lie in a free group. It is open, as far as we know, whether these lattices have that property. That it would give a hyperbolic group
  that is not residually finite is due to Lubotzky; see arXiv:1709.05949, Theorem 5.4, and Agol, Groves and Manning, arXiv:0802.0709.
- *Geometry, the idea.* Put `M` into a complete negatively curved `W` of higher dimension with the same group. Suppose `W` has a properly embedded totally geodesic submanifold `B` of codimension 2 with group `F`, the metric near `B` is `dr^2 + sinh^2(r) dt^2 + cosh^2(r) g_B` with `t` the angle, and `B` bounds a hypersurface homeomorphic to
  `B x [0, infinity)`. Then the double branched cover of `W` along `B` has group `Gamma *_F Gamma`, and the branched metric can be smoothed with negative curvature as in Gromov and Thurston. So the Riemannian question, for complete manifolds, would be tied to the congruence subgroup problem.
- *Exact step where it breaks.* `B` contains the convex hull of `F`. If `M` is totally geodesic in `W`, then `B` and `M` meet in a closed totally geodesic submanifold of dimension at least 2 with group `F`. It is compact, as `M` is, but the group of a closed aspherical manifold of
  dimension at least 2 is not free. So `M` cannot be totally geodesic, and the metric of `W` has to be changed near the core of `F` such that `B` leaves `M` there, with control of the curvature on a region of fixed size. We have not done this.
- *What is missing even then.* The manifold would be complete but not closed, and the congruence subgroup property would be an assumption.
- *What would revive it.* A combination theorem: if two convex cocompact negatively curved manifolds share a malnormal quasiconvex free subgroup, the amalgam is the group of a convex cocompact negatively curved manifold of some dimension.
