---
rg: 2
id: small-ricci-energy-forces-standard-four-manifold
kind: claim
title: A nonnegatively curved simply connected closed four-manifold with small trace-free Ricci energy is one of three standard manifolds (OpenAI)
distinct_from:
  einstein-four-manifolds-nonnegative-curvature: that classifies the metrics that are exactly Einstein; this allows a small error and determines only the smooth manifold.
---

**ESTABLISHED (literature import)** by `small-ricci-energy-forces-standard-four-manifold-citation`. The result is OpenAI's, not ours.

For a Riemannian four-manifold let `E = Ric - (Scal/4) g` be the trace-free part of the Ricci tensor. The integral of `|E|^2` does not change when the
metric is multiplied by a constant.

**Theorem.** There is a constant `e > 0` such that every closed connected and simply connected smooth Riemannian four-manifold with nonnegative sectional curvature
and `integral of |E|^2 < e` is diffeomorphic to `S^4`, `CP^2` or `S^2 x S^2` with the standard smooth structure (orientation is not prescribed).

**What it gives us.**

- On a closed simply connected four-manifold that is not one of these three, every nonnegatively curved metric has trace-free Ricci energy at
  least `e`, with the same `e` for all such manifolds.
- The paper derives the theorem from the classification of the metrics that are exactly Einstein, see `einstein-four-manifolds-nonnegative-curvature`.
- No bound on volume, diameter or injectivity radius is needed. No page of ours uses the theorem so far.

**What it does not say.** The value of `e` is not given in the introduction. The conclusion is about the smooth manifold and says nothing on the shape of the given metric.

Source: OpenAI, *An L^2 Einstein Gap for Nonnegatively Curved Four-Manifolds*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/An-L2-Einstein-Gap-for-Nonnegatively-Curved-Four-Manifolds-October-5-2026
