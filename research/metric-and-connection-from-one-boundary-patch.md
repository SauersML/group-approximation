---
rg: 2
id: metric-and-connection-from-one-boundary-patch
kind: claim
title: "Boundary measurements at zero frequency on any nonempty open patch determine, up to a diffeomorphism and a change of frame, a smooth metric and a smooth unitary connection of rank two in dimension at least three (OpenAI)"
---

**ESTABLISHED (literature import)** by `metric-and-connection-from-one-boundary-patch-citation`. The result is OpenAI's, not ours.

Let `M` be a compact connected smooth manifold of dimension at least 3 with nonempty smooth boundary, and `G` a nonempty open proper subset of the boundary. For a smooth Riemannian metric `g` and a smooth unitary connection `d + A` on the trivial bundle `M x C^2` let `u_f` be the solution of `(d+A)^* (d+A) u = 0` with boundary value `f`, where `f` has values in `C^2` and is smooth with compact
support in `G`. The measurements on `G` are the numbers: the integral over `M` of the inner product of `(d+A) u_f` and `(d+A) u_h`, for all such `f` and `h`.

**Theorem.** If `(g_1, A_1)` and `(g_2, A_2)` give the same measurements on `G`, there are a diffeomorphism `F` of `M` and a smooth map `U` from `M` to the unitary group `U(2)`, with `F` the identity and `U = 1` on `G`, such that

    g_2 = F^* g_1,        A_2 = U^(-1) (F^* A_1) U + U^(-1) dU.

Conversely such changes do not alter the measurements.

**What it does not say.** The bundle is trivial and of rank two, and metric and connection are smooth. Dimension two is not covered.

Source: OpenAI, *Determination of a metric and a unitary connection from one boundary patch*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Determination-of-a-metric-and-a-unitary-connection-from-one-boundary-patch-October-5-2026
