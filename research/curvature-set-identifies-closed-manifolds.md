---
rg: 2
id: curvature-set-identifies-closed-manifolds
kind: claim
artifacts: []
title: "On every closed manifold of dimension at least five a generic metric is identified, up to finite covers, by the bare set of its curvature tensors"
distinct_from:
  curvature-identifies-closed-manifolds: that asks for more, namely the same when the two sets of curvature tensors are only close to each other, so that curvature conditions are open conditions; here the two sets are exactly equal.
  curvature-jets-identify-closed-manifolds: that uses derivatives of the curvature as well; here only the curvature tensor is used.
---
**In plain words.** Walk through a closed curved space and write down, at every point, how the space is curved there. Throw away the map: keep only the set of all the curvature values, without any note of where they occurred. For almost every way of curving the space, this bare set still determines the space, up to finite covers. Finite covers cannot be told apart in this way, because a cover looks the same near every point.

All manifolds are closed, connected and smooth, of dimension `n >= 5`. For a metric `g` let `A(g)` be the set of all its curvature tensors, at all points and in all orthonormal frames.

**Theorem.** *Every `M` has a dense set of metrics `g` (a countable intersection of open dense sets) such that every `(N,h)` with `A(h) = A(g)` has a locally isometric finite covering `N -> M`.*

**Corollary.** *Two such metrics, on any two manifolds, with the same set of curvature tensors are isometric.*

*Idea.* The curvature tensor of a generic metric determines the point and, up to sign, the frame. So `N` has a map `f` to `M`. The second Bianchi identity is a linear system for the differential of `f` and the difference of the two connections. For generic `g` its only solutions are multiples of the identity, and this makes `f` a local isometry.

**How it relates to the open question.** Here the two sets are exactly equal; in `curvature-identifies-closed-manifolds` they are only nearly equal, which is what open conditions on the curvature need. That is proved for `n >= 9` (`curvature-tensor-identifies-closed-manifolds`) and open for `5 <= n <= 8`.

**What is known, and what is added.**

- *With all derivatives of the curvature this is classical.* If two spaces have exactly the same set of values of the curvature and all its derivatives, and these values separate points, they are related by coverings. This is E. Cartan's equivalence method in its global form: P. Olver, *Equivalence, Invariants, and Symmetry* (1995), Theorem 14.30, which we know from R. L. Fernandes and I. Struchiner, [arXiv:1103.5850](https://arxiv.org/abs/1103.5850), Corollary 6.10. Both speak of coframes; a metric gives one on its frame bundle. What the theorem adds is that from dimension 5 on **no derivatives are needed**: the second Bianchi identity makes up for them.
- *When a map is given.* R. S. Kulkarni (*Curvature and metric*, 1970): for `n >= 4`, if the sectional curvature is nowhere constant, a diffeomorphism that carries it to the sectional curvature of the other space through its own differential is an isometry. Here no map is given. One is constructed, and the isometries of tangent spaces that match the curvature have at the start nothing to do with its differential. We know Kulkarni's theorem only from papers that quote it.
- *When the curvature is given as a field on one fixed manifold.* A. Rendall (*The continuous determination of spacetime geometry by the Riemann curvature tensor*, 1988): for `n >= 4` it determines a generic Lorentz metric up to a constant factor. We know this from the abstract. Here only the set of values is given.

**Limits.** In dimension 3 there are continuous families of left-invariant metrics on `SU(2)` with the same curvature tensor that are pairwise not even locally isometric: Lin, Schmidt and Sutton, [arXiv:1910.14118](https://arxiv.org/abs/1910.14118), Section 1.5, who give credit to earlier papers. For dimension 4 the method gives nothing. If `A(h)` is only a part of `A(g)`, one case is left open in the proof.

Proof: `curvature-set-identifies-closed-manifolds-proof`.

## Status

Proved by us, and read as correct by two independent readers (AI agents, not human experts). One of them also checked the central linear system by machine, for `n = 5, 6, 7`. The wording was changed a little after the reading.
We found no earlier source for the theorem in about 65 web searches for this and the neighbouring theorems, read mostly in excerpts, on 16 and 17 December 2026. *Not searched:* arXiv's own search, MathSciNet, zbMATH, Google Scholar. *Not opened:* the originals of Olver, Kulkarni and Rendall, and Lastaria and Tricerri, *Curvature-orbits and locally homogeneous Riemannian manifolds* (1993), whose title is close.
