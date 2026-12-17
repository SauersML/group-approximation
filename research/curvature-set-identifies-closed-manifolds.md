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

**Limits.** In dimension 3 there are different homogeneous metrics with the same curvature tensor, for example continuous families of left-invariant metrics on `SU(2)` (Lin, Schmidt and Sutton, [arXiv:1910.14118](https://arxiv.org/abs/1910.14118), Section 1.5, with credit to earlier papers). For dimension 4 the method gives nothing. If `A(h)` is only a part of `A(g)`, one case is left open in the proof.

Proof: `curvature-set-identifies-closed-manifolds-proof`.

## Status

Proved by us, and read as correct by two independent readers (AI agents, not human experts). One of them also checked the central linear system by machine, for `n = 5, 6, 7`. The wording was changed a little after the reading.
We found no earlier statement in about sixty web searches on 16 and 17 December 2026, most of them read in excerpts. *Not searched:* arXiv's own search, MathSciNet, zbMATH and Google Scholar.

## What is known

- **With all derivatives of the curvature this is classical.** If the invariants of a coframe separate points locally, two spaces with the same set of values of all invariants have a common cover: P. Olver, *Equivalence, Invariants, and Symmetry* (1995), Theorem 14.30, as quoted by R. L. Fernandes and I. Struchiner ([arXiv:1103.5850](https://arxiv.org/abs/1103.5850), Corollary 6.10). The curvature and its covariant derivatives are such invariants on the frame bundle. With them the theorem for closed manifolds follows in a few lines (our inference; the two texts do not speak of closed manifolds). The point here is that no derivatives are needed from dimension 5 on.
- **With a given map between the manifolds.** R. S. Kulkarni (*Curvature and metric*, 1970): for `n >= 4`, if the sectional curvature is nowhere constant, a diffeomorphism that carries sectional curvature to sectional curvature through its own differential is an isometry. S.-T. Yau (1974) treats dimension 3. (Known to us from later papers that quote them.) Here no map is given, and the curvatures at two points are compared through some isometry of the tangent spaces.
