---
rg: 2
id: curvature-tensor-identifies-closed-manifolds
kind: claim
artifacts: []
title: "In dimension at least 41 every closed manifold carries a metric whose curvature tensor identifies it up to finite covers, so curvature conditions express exactly the properties that pass to finite covers"
distinct_from:
  curvature-identifies-closed-manifolds: that is the question for every dimension at least 5; it stays open for the dimensions 5 to 40.
  curvature-jets-identify-closed-manifolds: that uses derivatives of the curvature as well, and holds in every dimension at least 2.
---
**In plain words.** Curvature is measured at single points, topology is about the whole space. A finite cover of a space looks the same near every point as the space itself, so a condition on the curvature that holds for a space also holds for its finite covers. From dimension 41 on, this is the only limit to what curvature can say. For example, there is a condition on the curvature tensor that a closed manifold of dimension 41 can satisfy if and only if it is simply connected, another one that only the standard sphere can satisfy, and one for every other property that passes to finite covers.

This answers the question `curvature-identifies-closed-manifolds` for all dimensions `n >= 41`.

**For triangulations the same phenomenon is in print.** D. Cooper, L. Mavrakis and P. Patel, *Combinatorial characterizations and branched manifolds* ([arXiv:2510.06514](https://arxiv.org/abs/2510.06514), 2025), study families of manifolds that are given by a finite list of allowed local triangulations. Their Theorem 6.2, applied to a closed manifold `M`, says that there is such a list whose manifolds are exactly the finite covers of `M`. Here the local data are the curvature tensors of a metric, which may vary continuously.

All manifolds are closed, connected and smooth, of dimension `n`. `A(g)` is the set of all curvature tensors of a metric `g`, at all points and in all orthonormal frames.

**Theorem.** *Let `n >= 41`. Every `M` has a metric `g` and an `ε > 0` such that every `N` that has a metric `h` with `A(h)` in the `ε`-neighbourhood of `A(g)` is a finite cover of `M`.*

**Corollary.** *Let `n >= 41`. A class of closed `n`-manifolds, closed under diffeomorphisms, is given by an open `O(n)`-invariant condition on the curvature tensor if and only if it contains with `M` all finite covers of `M`.*

Nothing is assumed about the size of `N` or about how fast its curvature changes. The proof gives no value for `ε`, and the conditions are not explicit.

Proof: `curvature-tensor-identifies-closed-manifolds-proof`.

**The idea.** For a generic `g` the curvature tensor at a point tells the point and, up to sign, the frame. So `N` has a map to `M`. The danger is that the curvature of `N` jumps, at finer and finer scales, between values that belong to different points of `M`. Look at the first scale at which it changes by a fixed small amount, and enlarge that scale to size 1. In the limit one gets a map from flat space to the frames of `M` under which the curvature of `M` still satisfies the Bianchi identity. For a generic metric this forces the map to respect lengths up to a constant factor, and the connection. But flat space has no curvature, so the factor is 0 and the map is constant. So the first scale does not exist, `N` is locally close to `M`, and the map is a covering.

**Why 41.** The proof needs two statements of linear algebra about generic curvature tensors. A rough count of dimensions gives them from 41 on. For the dimensions 9 to 40 they can be reduced to a finite computation of ranks, which is under way; the dimensions 5 to 8 are open. See the open question.

## Status

Proved by us. Two independent readers (AIs, not human experts) read one half each, the analysis and the algebra, and found no gap; the sentences they asked for are in the text. The lemma about generic metrics that is used comes from `curvature-tensor-and-tangent-bundle-proof` and was read by a third.
We found no earlier answer in short web searches, read in excerpts, on 16 December 2026. *Not searched yet:* arXiv, MathSciNet, Zenodo. *Not opened:* Gromov's texts on curvature and stability, where a remark of this kind could be found.

**Related, seen in excerpts only.** R. S. Kulkarni (*Curvature and metric*, Ann. of Math. 1970) and S.-T. Yau (*Curvature preserving diffeomorphisms*, Ann. of Math. 1974): a diffeomorphism that preserves sectional curvature is, in most cases, an isometry. There a map between the manifolds is given. Here only the values of the curvature are given, and only approximately. *Known to us by title or abstract only:* A. Rendall (Class. Quantum Grav. 5, 1988) and M. Mostow and S. Shnider (Commun. Math. Phys. 90, 1983) on whether a generic metric or connection depends continuously on its curvature, on a fixed manifold.
