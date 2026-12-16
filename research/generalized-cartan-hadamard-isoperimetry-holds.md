---
rg: 2
id: generalized-cartan-hadamard-isoperimetry-holds
kind: claim
title: In a complete simply connected manifold of sectional curvature at most kappa <= 0 every set of finite volume has at least the perimeter of the model ball of the same volume (OpenAI)
distinct_from:
  cat0-spaces-have-euclidean-sharp-fillings: that fills cycles in proper CAT(0) spaces with the Euclidean constant; this bounds the perimeter of sets in manifolds, for every upper curvature bound kappa <= 0.
---

**ESTABLISHED (literature import)** by `generalized-cartan-hadamard-isoperimetry-holds-citation`. The result is OpenAI's, not ours.

Let `M` be a complete simply connected smooth Riemannian manifold of dimension `n >= 2` with all sectional curvatures at most `kappa`, where `kappa <= 0`. The *perimeter* `P(E)` of a measurable set `E` in `M` is the total variation
of its indicator function; for a relatively compact domain with smooth boundary it is the area of the boundary.

**Theorem** (comparison). If `E` has finite volume and finite perimeter, then `P(E)` is at least the perimeter of a ball of the same volume in the simply connected `n`-dimensional space of constant curvature `kappa`.

For `kappa = 0` this says `P(E) >= n w_n^(1/n) vol(E)^((n-1)/n)`, where `w_n` is the volume of the Euclidean unit ball.

**Theorem** (equality for `kappa = 0`). Let `E` be bounded, with positive volume and finite perimeter. Then equality holds if and only if `E` agrees, up to a set of volume zero, with an open region whose induced
metric is isometric to a round Euclidean ball.

**What it gives us.**

- *A linear inequality in negative curvature.* If `kappa = -b^2 < 0`, then `P(E) >= (n-1) b vol(E)`: for the area `A(r)` and the volume `V(r)` of a ball of radius `r` in the model space `V' = A` and
  `A' = (n-1) b coth(br) A >= (n-1) b V'`, and both vanish at `r = 0`, so `A >= (n-1) b V`.
- By a corollary of the paper the first Dirichlet eigenvalue of a relatively compact smooth domain in `M` is at least that of the model ball of the same volume.
- The companion paper on fillings of cycles in CAT(0) spaces is the page `cat0-spaces-have-euclidean-sharp-fillings`.

**What it does not say.** The introduction states no theorem on equality for `kappa < 0`. The equality theorem describes the region `E` only; `M` need not be flat outside it.

Source: OpenAI, *Generalized Cartan–Hadamard isoperimetry and Euclidean equality rigidity*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Generalized-Cartan-Hadamard-isoperimetry-and-Euclidean-equality-rigidity-September-23-2026
