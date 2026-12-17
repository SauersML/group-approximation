---
rg: 2
id: non-mf-via-a-dirac-index
kind: route
title: "Dead. Let the near-representations of a group twist a Dirac operator on a manifold of positive scalar curvature until its index is zero and nonzero at once"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - psc-manifold-with-nonzero-twisted-index-exists
---

**This road is closed as far as it compares the index with the rank times a fixed number.** The obstacle is a theorem: `twisted-dirac-index-vanishes-on-psc-manifolds`. What it does not close is listed at the end.

**The idea.** Let `z` be central in `G`. If matrices imitate `G` and `z` is a scalar other than 1, their values along the loops of a manifold `M` with fundamental group `G/<z>` form a bundle that is flat up to the scalar and a small error. If `M` has positive scalar curvature, the Dirac operator with values in this bundle has index 0. The index formula gives the rank `n` times a number that depends only on `M` and the scalar, up to an error of at most `C n e`, where `e` is the defect of the imitation. If this number isn't 0, there are no such matrices for small `e`.

**How far it got** (sketched, 17 December 2026). The error in the curvature is bounded by the defect of the imitation in the operator norm, independently of the size of the matrices. So the criterion works in principle, for `z` of order 2 with `w_2(M)` in the place of the scalar, and for `z` of infinite order with a small angle. Only one manifold was missing.

**Where it dies.** The number is always 0. The universal cover of `M` carries the group `G` itself, with `z` as the same scalar, and it has the same index per dimension.

**What would be needed instead.** Something that matrices do and the regular representation doesn't: `every-group-has-trivial-stably-finite-radical`. One such thing is in the error term. It is small per dimension, but it can be a nonzero integer. For the clock and shift matrices of size `n`, whose defect is about `1/n`, the bundle on the 2-torus has Chern number 1 or -1 for every `n`. So a group that forces Chern numbers of these bundles to be nonzero, on a manifold of positive scalar curvature, would not be touched by the theorem. We know no such group.

**Not closed either.** Other reasons for an index to be 0, manifolds with boundary (eta and rho invariants), and indices modulo 2.
