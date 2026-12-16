---
rg: 2
id: weak-mtw-gives-convex-domains-and-holder-maps
kind: claim
title: On a compact Riemannian manifold with the weak Ma-Trudinger-Wang condition all tangent injectivity domains are convex, and optimal maps between densities with values between two positive constants are homeomorphisms, Hoelder in both directions with uniform constants (OpenAI)
---

**ESTABLISHED (literature import)** by `weak-mtw-gives-convex-domains-and-holder-maps-citation`. The result is OpenAI's, not ours.

Let `M` be a smooth connected compact Riemannian manifold without boundary, of dimension at least 2, `d` its distance and `c = d^2/2`. The *tangent injectivity domain* at `x` is the open set `I(x)` of all `v` in `T_x M` for which the geodesic `t -> exp_x(tv)` is still minimizing on `[0, a]` for some `a > 1`. The *weak Ma--Trudinger--Wang condition* says that

`-(3/2) (d^2/ds^2) (d^2/dt^2) c(exp_x(t xi), exp_x(v + s eta)) >= 0` at `s = t = 0`

for all `x`, all `v` in `I(x)` and all orthogonal `xi, eta` in `T_x M`.

**Theorem.** Under this condition `I(x)` is convex for every `x`.

**Theorem** (second paper). Let `M` satisfy this condition, and let `0 < l <= L`. There are `a` in `(0, 1]` and `C`, depending only on `M`, `l` and `L`, such that for all measurable probability densities `r_0, r_1` on `M` with values in `[l, L]` almost everywhere, the optimal map from `r_0 vol` to `r_1 vol` for the cost `c`, which is unique almost everywhere, agrees almost everywhere with a homeomorphism `T` of `M`, and

`d(T(x), T(y)) <= C d(x, y)^a` and `d(T^(-1)(x), T^(-1)(y)) <= C d(x, y)^a` for all `x, y`.

**What it does not say.** Strict convexity is not claimed, and nothing is said about the regularity of the boundary of `I(x)`. The exponent `a` is not explicit, and the constants are for one fixed metric. Points that are conjugate and cut at the same time are allowed.

Source: OpenAI, *Global Support and Convex Injectivity Domains under Weak MTW*, 25 September 2026, https://github.com/openai/math/tree/main/preprints/Global-Support-and-Convex-Injectivity-Domains-under-Weak-MTW-September-25-2026

Source: OpenAI, *Uniform Bi-Hölder Transport from Weak MTW*, 25 September 2026, https://github.com/openai/math/tree/main/preprints/Uniform-Bi-Holder-Transport-from-Weak-MTW-September-25-2026
