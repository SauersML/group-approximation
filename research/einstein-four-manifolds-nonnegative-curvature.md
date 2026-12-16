---
rg: 2
id: einstein-four-manifolds-nonnegative-curvature
kind: claim
title: Closed Einstein four-manifolds with positive constant and nonnegative sectional curvature are covered by three models (OpenAI)
distinct_from:
  small-ricci-energy-forces-standard-four-manifold: that is about metrics that are only nearly Einstein and determines the smooth manifold; this determines the metric.
---

**ESTABLISHED (literature import)** by `einstein-four-manifolds-nonnegative-curvature-citation`. The result is OpenAI's, not ours.

Let `(M, g)` be a closed connected smooth Riemannian four-manifold with `Ric = 3g` and nonnegative sectional curvature.

1. Its universal Riemannian cover is isometric to the round sphere `S^4` of curvature one, to `CP^2` with the Fubini--Study metric scaled so that `Ric = 3g`
   (sectional curvatures between 1/2 and 2), or to the product
   of two round two-spheres of radius `1/sqrt(3)`.
2. If the sectional curvature of at least one tangent plane is zero, the cover is the product of the two spheres.

*Strictly positive sectional curvature.* If the sectional curvature of every tangent plane is positive, then `M` itself is, up to scale, the round `S^4`, the round `RP^4` or `CP^2` with the Fubini--Study metric. This is the main theorem of an earlier paper of OpenAI, the second source below.

The number 3 only fixes the scale: every Einstein metric with positive constant can be brought to this form.

**What it gives us.**

*The fundamental group of such a manifold has order 1, 2 or 4* (short proof here). By part 1 the universal cover has Euler characteristic 2, 3 or 4, and the order of the group
divides it. Order 3 would need a free isometric action of a group of order three on `CP^2`. Its elements lie in
`PU(3)`, the identity component of the isometry group, because the isometry group has two components. But every element of `PU(3)` has an eigenvector, and so a fixed point.

**What it does not say.** Nothing about Einstein metrics with zero or negative constant, and nothing without the condition on the sectional curvature.

Source: OpenAI, *Zero-Plane Rigidity for Einstein Four-Manifolds*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Zero-Plane-Rigidity-for-Einstein-Four-Manifolds-October-4-2026

Source for strictly positive curvature: OpenAI, *Positively curved Einstein four-manifolds*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Positively-curved-Einstein-four-manifolds-September-23-2026
