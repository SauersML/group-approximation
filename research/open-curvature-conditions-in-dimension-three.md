---
rg: 2
id: open-curvature-conditions-in-dimension-three
kind: claim
title: "In dimension three every open curvature condition holds on all orientable hyperbolic manifolds or on all orientable spherical ones, so curvature cannot identify a closed 3-manifold up to finite covers"
---

**Proved by us** (`open-curvature-conditions-in-dimension-three-proof`), by hand, on 17 December 2026. One independent reader (an AI, not a human expert) read it and called it correct; the changes of wording that the reader asked for are in the text. A question of our own. We have searched only a little so far and found no earlier source for the statement.

## In plain words

A curvature condition is a list of curvatures that are allowed at a point. "Open" means: if a curvature is allowed, so are all curvatures close to it. In dimension at least 5 such conditions are as sharp as they can be: for every closed manifold `M` there is one that holds exactly on the finite covers of `M` (`curvature-tensor-identifies-closed-manifolds`).

In dimension 3 the opposite is true. Take any open condition that is not empty. Then it holds, for suitable metrics, on **all** orientable hyperbolic 3-manifolds, or on **all** orientable spherical ones (the sphere, all lens spaces, and so on). No open condition can single out one 3-manifold with its covers.

## Precise statement

The curvature tensor of a 3-manifold at a point is given by three numbers, the sectional curvatures `a, b, c` of the three planes that are orthogonal to the three eigenvectors of the Ricci tensor.

**Theorem.** *Let `N` be a closed orientable 3-manifold with a metric of constant curvature `κ`. For all `a, b, c` with `a + b + c = 3κ` and all `ε > 0` there is a metric on `N` whose three numbers are within `ε` of `a, b, c` at every point.*

**Corollary.** *Conjectures 1 and 2 on the page `curvature-identifies-closed-manifolds` are false for `n = 3`, for every closed 3-manifold `M`, every metric on it and every `ε`. For the metrics `g` in an open and dense set there are even infinitely many closed 3-manifolds `N`, not finite covers of `M`, that have a metric `h` whose set of curvature tensors `A(h)` is contained in `A(g)`.*

## Why dimension 3 is different

High ripples of a metric in one direction change its curvature at once, by a symmetric form on the plane orthogonal to that direction. In dimension 3 these changes point in so many directions that they leave only the mean of `a, b, c` fixed. In high dimensions they form a thin cone in the space of all curvature tensors, and the curvature of a generic metric runs transversally to it, so ripples would leave the allowed set.

## Remarks

- *Exact values are another matter.* If the three numbers are required to be exactly constant, there are obstructions: Aazami and Melby-Thompson, *On the principal Ricci curvatures of a Riemannian 3-manifold* ([arXiv:1508.02667](https://arxiv.org/abs/1508.02667)), exclude the Ricci eigenvalues `(-m, f, f)` with a constant `m > 0` and a function `f > 0` on closed manifolds. The Theorem gives metrics that come as close to such values as we like.
- *Homogeneous examples.* Suppose that at one point of `M` the product of the three Ricci eigenvalues of `g` is positive, and that they are not of the form `t, -t, -t`. Then this one triple already occurs, exactly and at all points, on closed quotients of a unimodular Lie group with a left invariant metric (from Milnor's formulas for the Ricci curvature of such metrics), and some of these quotients are not finite covers of `M`. The reader's examples: lens spaces for `SU(2)`; quotients that belong to the triangle groups `(2,3,p)` for the universal cover of `SL(2,R)`; torus bundles of different real quadratic fields for `E(1,1)`; the torus bundles with monodromy of order 4 and 6 for the universal cover of `E(2)`. So for such `g` there is an `N`, not a finite cover of `M`, with `A(h)` contained in `A(g)`. The triple `t, -t, -t` belongs to the Heisenberg group, and there this argument fails: one of its closed quotients is covered by all the others that are quotients by lattices.
- *Open:* the metrics `g` whose set `A(g)` has no interior point, apart from the homogeneous examples; and which `N` can have `A(h)` equal to `A(g)`.
- *Relation to known flexibility.* Every closed manifold of dimension at least 3 has a metric of negative Ricci curvature (Gao and Yau in dimension 3, Lohkamp in all dimensions). The Theorem is a statement of this kind in which the values are prescribed up to `ε`; the price is that `N` must have constant curvature with the right mean.
