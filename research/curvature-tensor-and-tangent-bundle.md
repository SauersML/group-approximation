---
rg: 2
id: curvature-tensor-and-tangent-bundle
kind: claim
artifacts: []
title: "In even dimensions at least 4 there is a condition on the curvature tensor that the sphere can satisfy and no other closed manifold can, and orientability is a curvature condition too"
distinct_from:
  curvature-tensor-identifies-closed-manifolds: that treats every property that passes to finite covers, but only in dimension at least 41; this works in small dimensions and sees only the tangent bundle.
  curvature-identifies-closed-manifolds: that is the open question for all dimensions at least 5.
---
**In plain words.** Every curvature condition that the round metric satisfies, such as positive or pinched curvature, also allows projective space, because the two look the same near every point. If one chooses another metric on the sphere, close to the round one, this is no longer so. In even dimensions there is a condition on the curvature tensor that a closed manifold can satisfy only if it is the sphere.

All manifolds are closed, connected and smooth, of dimension `n`. A class of manifolds is a *curvature condition* if there is an open `O(n)`-invariant set `U` of curvature tensors such that `M` is in the class if and only if `M` has a metric with all its curvature tensors in `U`.

1. *Sphere.* For even `n >= 4`, "diffeomorphic to the standard sphere" is a curvature condition.
2. *Orientation.* For even `n >= 4`, "orientable" is a curvature condition.
3. *Odd dimensions.* For odd `n >= 5`, `n ≠ 7`, there is an open invariant `U` such that the sphere has a metric with curvature in `U` and projective space has none.
4. *Tangent bundle.* For `n >= 5` the following are curvature conditions: to have a field of `k`-planes; to have an almost complex structure; for even `n`, to have Euler characteristic 0; for `n` divisible by 4, to be orientable and spin.
5. *One derivative.* For `n >= 5` every class that is closed under diffeomorphisms and finite covers is given by an open invariant condition on the curvature tensor and its first derivative.

Proof: `curvature-tensor-and-tangent-bundle-proof`. For generic metrics the curvature tensor at a point tells the point and, up to sign, the frame. So a manifold `N` with nearly the same curvature tensors as `M` has a map `f` to `M` with `TN = L ⊗ f*TM` for a line bundle `L`. The sphere uses the theorem of Brendle and Schoen on pinched curvature, projective space in odd dimensions a theorem of Adams.

## Status

Proved by us, and read as correct by one independent reader (an AI, not a human expert). We made no separate search for earlier sources of these five statements; the searches named at `curvature-identifies-closed-manifolds` did not show any.
