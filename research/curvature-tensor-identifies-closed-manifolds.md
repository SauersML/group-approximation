---
rg: 2
id: curvature-tensor-identifies-closed-manifolds
kind: claim
artifacts: []
title: "In dimension at least 9 every closed manifold carries a metric whose curvature tensor identifies it up to finite covers, so curvature conditions express exactly the properties that pass to finite covers"
distinct_from:
  curvature-identifies-closed-manifolds: that is the question for every dimension at least 5; it stays open for the dimensions 5 to 8.
  curvature-jets-identify-closed-manifolds: that uses derivatives of the curvature as well, and holds in every dimension at least 2.
---
**In plain words.** Curvature is measured at single points, topology is about the whole space. A finite cover of a space looks the same near every point as the space itself, so a condition on the curvature that holds for a space also holds for its finite covers. From dimension 9 on, this is the only limit to what curvature can say. For example, there is a condition on the curvature tensor that a closed manifold of dimension 9 can satisfy if and only if it is simply connected, another one that only the standard sphere can satisfy, and one for every other property that passes to finite covers.

This answers the question `curvature-identifies-closed-manifolds` for all dimensions `n >= 9`.

**For triangulations the same phenomenon is in print.** D. Cooper, L. Mavrakis and P. Patel, *Combinatorial characterizations and branched manifolds* ([arXiv:2510.06514](https://arxiv.org/abs/2510.06514), 2025), study families of manifolds that are given by a finite list of allowed local triangulations. Their Theorem 6.2, applied to a closed manifold `M`, says that there is such a list whose manifolds are exactly the finite covers of `M`. Here the local data are the curvature tensors of a metric, which may vary continuously.

All manifolds are closed, connected and smooth, of dimension `n`. `A(g)` is the set of all curvature tensors of a metric `g`, at all points and in all orthonormal frames.

**Theorem.** *Let `n >= 9`. Every `M` has a metric `g` and an `ε > 0` such that every `N` that has a metric `h` with `A(h)` in the `ε`-neighbourhood of `A(g)` is a finite cover of `M`.*

**Corollary.** *Let `n >= 9`. A class of closed `n`-manifolds, closed under diffeomorphisms, is given by an open `O(n)`-invariant condition on the curvature tensor if and only if it contains with `M` all finite covers of `M`.*

Nothing is assumed about the size of `N` or about how fast its curvature changes. The proof gives no value for `ε`, and the conditions are not explicit.

Proof: `curvature-tensor-identifies-closed-manifolds-proof`.

**The idea.** For a generic `g` the curvature tensor at a point tells the point and, up to sign, the frame. So `N` has a map to `M`. The danger is that the curvature of `N` jumps, at finer and finer scales, between values that belong to different points of `M`. Look at the first scale at which it changes by a fixed small amount, and enlarge that scale to size 1. In the limit one gets a map from flat space to the frames of `M` under which the curvature of `M` still satisfies the Bianchi identity. For a generic metric this forces the map to respect lengths up to a constant factor, and the connection. But flat space has no curvature, so the factor is 0 and the map is constant. So the first scale does not exist, `N` is locally close to `M`, and the map is a covering.

**Why 9.** The proof needs two statements of linear algebra about generic curvature tensors. One holds from dimension 5 on. The other says that a certain linear system has only the obvious solution. The systems for which this fails form a set, and one has to show that it has codimension larger than `n`. By Borel's fixed point theorem it is enough to look at three special values of the unknown, the highest weight vectors, and to bound one rank for each. This gives all dimensions from 10 on by hand. In dimension 9 the count just fails, and a small exact computation takes its place. The dimensions 5 to 8 are open; see the open question.

## Status

Proved by us. Two independent readers (AIs, not human experts) read it and found no gap: one the analysis, both the algebra. The sentences they asked for are in the text. Dimension 9 rests on a computation: the ranks of five linear systems with 405 unknowns, modulo a prime. One reader compared the program with the equation line by line. The other rebuilt the five systems from the formula printed in the proof, with a program of their own, and found the same ranks; so did five other systems with other random numbers. From dimension 10 on the proof is by hand. The program and its output are in `experiments/curvature-ranks-2026-12-17/`. The lemma about generic metrics that is used comes from `curvature-tensor-and-tangent-bundle-proof` and was read by a third.
We found no earlier answer, and nobody who asked the question, in two rounds of searches (web and DataCite, mostly read in excerpts) on 16 and 17 December 2026. *Not searched yet:* arXiv's own search, MathSciNet, zbMATH, Google Scholar. The nearest text that we saw is by M. Gromov, *Sign and geometric meaning of curvature* (1991): near its end it discusses classes of metrics that are given by an `O(n)`-invariant convex cone of curvature tensors. We saw it only in excerpts, and read only one of Gromov's texts on curvature as a whole.

**Related, seen in excerpts only.** R. S. Kulkarni (*Curvature and metric*, Ann. of Math. 1970) and S.-T. Yau (*Curvature preserving diffeomorphisms*, Ann. of Math. 1974): a diffeomorphism that preserves sectional curvature is, in most cases, an isometry. There a map between the manifolds is given. Here only the values of the curvature are given, and only approximately. *Known to us by abstract only:* A. Rendall, *The continuous determination of spacetime geometry by the Riemann curvature tensor* (Class. Quantum Grav. 5, 1988): for `n >= 4` the curvature tensor of a generic Lorentz metric determines the metric up to a constant factor, and continuously. There the manifold is fixed, the curvature is a field on it, and all derivatives count for closeness. M. Mostow and S. Shnider (Commun. Math. Phys. 90, 1983) treat the same question for connections. *Known by title only:* J. B. Manchak, *Does the curvature structure of spacetime determine its topology?*
