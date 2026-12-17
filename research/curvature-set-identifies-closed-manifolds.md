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

**How it relates to the open question.** Here the two sets are exactly equal; in `curvature-identifies-closed-manifolds` they are only nearly equal, which is what open conditions on the curvature need. That is proved for `n >= 41` (`curvature-tensor-identifies-closed-manifolds`) and open for `5 <= n <= 40`.

**Limits.** In dimension 3 there are different homogeneous metrics with the same curvature tensor. For dimension 4 the method gives nothing. If `A(h)` is only a part of `A(g)`, one case is left open in the proof.

Proof: `curvature-set-identifies-closed-manifolds-proof`.

## Status

Proved by us, and read as correct by two independent readers (AI agents, not human experts). One of them also checked the central linear system by machine, for `n = 5, 6, 7`. The wording was changed a little after the reading.
Novelty has not been searched yet, apart from two short web searches on 16 December 2026 that found no source.
