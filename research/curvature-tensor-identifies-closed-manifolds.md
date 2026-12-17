---
rg: 2
id: curvature-tensor-identifies-closed-manifolds
kind: claim
artifacts: []
title: "In dimension at least 5 every closed manifold carries a metric whose curvature tensor identifies it up to finite covers, so curvature conditions express exactly the properties that pass to finite covers"
distinct_from:
  curvature-identifies-closed-manifolds: that is the question, with its history and the attempts; this is the answer.
  curvature-jets-identify-closed-manifolds: that uses derivatives of the curvature as well, and holds in every dimension at least 2.
---
**In plain words.** Curvature is measured at single points, topology is about the whole space. A finite cover of a space looks the same near every point as the space itself, so a condition on the curvature that holds for a space also holds for its finite covers. From dimension 5 on, this is the only limit to what curvature can say. For example, there is a condition on the curvature tensor that a closed manifold of dimension 5 can satisfy if and only if it is simply connected, another one that only the standard sphere can satisfy, and one for every other property that passes to finite covers.

This answers the question `curvature-identifies-closed-manifolds` for all dimensions `n >= 5`. In dimension 2 the statement is false, and in dimension 3 too (`open-curvature-conditions-in-dimension-three`). In dimension 4 it is open.

**For triangulations the same phenomenon is in print.** D. Cooper, L. Mavrakis and P. Patel, *Combinatorial characterizations and branched manifolds* ([arXiv:2510.06514](https://arxiv.org/abs/2510.06514), 2025), study families of manifolds that are given by a finite list of allowed local triangulations. Their Theorem 6.2, applied to a closed manifold `M`, says that there is such a list whose manifolds are exactly the finite covers of `M`. Here the local data are the curvature tensors of a metric, which may vary continuously.

All manifolds are closed, connected and smooth, of dimension `n`. `A(g)` is the set of all curvature tensors of a metric `g`, at all points and in all orthonormal frames.

**Theorem.** *Let `n >= 5`. Every `M` has a metric `g` and an `ε > 0` such that every `N` that has a metric `h` with `A(h)` in the `ε`-neighbourhood of `A(g)` is a finite cover of `M`.*

**Corollary.** *Let `n >= 5`. A class of closed `n`-manifolds, closed under diffeomorphisms, is given by an open `O(n)`-invariant condition on the curvature tensor if and only if it contains with `M` all finite covers of `M`.*

Nothing is assumed about the size of `N` or about how fast its curvature changes. The proof gives no value for `ε`, and the conditions are not explicit.

Proof: `curvature-tensor-identifies-closed-manifolds-proof`.

**The idea.** For a generic `g` the curvature tensor at a point tells the point and, up to sign, the frame. So `N` has a map to `M`. The danger is that the curvature of `N` jumps, at finer and finer scales, between values that belong to different points of `M`. Look at the first scale at which it changes by a fixed small amount, and enlarge that scale to size 1. In the limit one gets a map from flat space to the frames of `M` under which the curvature of `M` still satisfies the Bianchi identity. For a generic metric this forces the map to respect lengths up to a constant factor, and the connection. But flat space has no curvature, so the factor is 0 and the map is constant. So the first scale does not exist, `N` is locally close to `M`, and the map is a covering.

**Why 5.** The proof needs two statements of linear algebra about generic curvature tensors. One holds from dimension 5 on. The other says that a certain linear system has only the obvious solution. The systems for which this fails form a set, and one has to show that it has codimension larger than `n`. By Borel's fixed point theorem it is enough to look at special values. From dimension 10 on these are the three highest weight vectors of the unknown, and one bounds one rank for each by hand. In the dimensions 5 to 9 one looks at special curvature tensors, and finite exact computations take the place of the last step. In dimension 5 there is one more equation than unknowns, so the second statement should fail at some points of `M`; there it is enough to know that these points form a set of small dimension. In dimension 4 the second statement fails at every point, and by the count the first one should fail along a surface.

## Status

Proved by us. *The analysis, and everything from dimension 9 on,* was read by two independent readers (AIs, not human experts), who found no gap: one the analysis, both the algebra. The sentences they asked for are in the text. *The linear algebra in the dimensions 5 to 8* was read by the reader of the algebra, who called the text and the programs correct before the programs ran; *the additional analysis in dimension 5* (Section 7) by the reader of the analysis, who found no gap. Four steps of Section 7, on smoothness and on signs, had been suggested by this reader for an earlier draft; these four were read independently by the reader of the algebra, who found them correct. The lemma about generic metrics that is used comes from `curvature-tensor-and-tangent-bundle-proof` and was read by a third.

The dimensions 5 to 9 rest on computations: ranks of matrices with integer entries, modulo a prime. From dimension 10 on the proof is by hand. For the dimensions 7, 8 and 9, and for all of the dimensions 5 and 6 but one step, two programs that were written independently give the same ranks. The remaining step (the case `E = 0` in the dimensions 5 and 6) has one program so far; the reader compared it with the equation and tested its arithmetic. Programs and outputs: `experiments/curvature-ranks-2026-12-17/`.

We found no earlier answer, and nobody who asked the question, in two rounds of searches (web and DataCite, mostly read in excerpts) on 16 and 17 December 2026. *Not searched yet:* arXiv's own search, MathSciNet, zbMATH, Google Scholar. The nearest text that we saw is by M. Gromov, *Sign and geometric meaning of curvature* (1991): near its end it discusses classes of metrics that are given by an `O(n)`-invariant convex cone of curvature tensors. We saw it only in excerpts, and read only one of Gromov's texts on curvature as a whole.

**Related, seen in excerpts only.** R. S. Kulkarni (*Curvature and metric*, Ann. of Math. 1970) and S.-T. Yau (*Curvature preserving diffeomorphisms*, Ann. of Math. 1974): a diffeomorphism that preserves sectional curvature is, in most cases, an isometry. There a map between the manifolds is given. Here only the values of the curvature are given, and only approximately. *Known to us by abstract only:* A. Rendall, *The continuous determination of spacetime geometry by the Riemann curvature tensor* (Class. Quantum Grav. 5, 1988): for `n >= 4` the curvature tensor of a generic Lorentz metric determines the metric up to a constant factor, and continuously. There the manifold is fixed, the curvature is a field on it, and all derivatives count for closeness. M. Mostow and S. Shnider (Commun. Math. Phys. 90, 1983) treat the same question for connections. *Known by title only:* J. B. Manchak, *Does the curvature structure of spacetime determine its topology?*
