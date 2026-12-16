---
rg: 2
id: spacetime-penrose-inequality-for-enclosing-area
kind: claim
title: "Asymptotically flat initial data with the dominant energy condition outside a weakly future trapped boundary have mass at least (1/2)(A/omega)^((n-2)/(n-1)), where A is the least area enclosing the boundary (OpenAI)"
---

**ESTABLISHED (literature import)** by `spacetime-penrose-inequality-for-enclosing-area-citation`. The result is OpenAI's, not ours.

**Data.** Let `n >= 3`, and let `X` be a smooth connected orientable `n`-manifold with nonempty compact smooth boundary `S`, with a metric `g`, complete with `S` included, and a symmetric 2-tensor `K`, both smooth up to `S`. Outside a compact set, `X` is one coordinate end `|x| > R_0` in `R^n`; put `r = |x|`. Let

    2 mu = R_g + (tr K)^2 - |K|^2,        J = div(K - (tr K) g),

and suppose that `mu >= |J|`, that `mu` and `|J|` are integrable, that the ADM energy `E` and momentum `P` exist as finite limits, and that on every component of `S`, with normal into `X`, the mean curvature plus the trace of `K` along `S` is at most 0.

**Enclosing area.** Let `A` be the infimum of the areas of all enclosing cuts. A cut is the whole boundary of a connected smooth region `D`, closed in `X` and with interior inside that of `X`, that contains the far part of the end; the boundary must be compact, smooth, embedded and two-sided, and parts of it that lie on `S` count. Let `omega` be the area of the unit sphere in `R^n`.

**Theorem.** Suppose that `g - delta = O_6(r^(-q))` and `K = O_5(r^(-1-q))` for some `q` with `(n-2)/2 < q < n-2`, where the index counts the derivatives that are controlled, and that `A > 0`. Then `E > |P|` and

    sqrt(E^2 - |P|^2)  >=  (1/2) (A/omega)^((n-2)/(n-1)).

The factor 1/2 and the exponent are sharp for every `n >= 3`. For `n = 3` the right side is `sqrt(A/(16 pi))`.

**Dimensions three and four.** For `n = 3` and `n = 4` it is enough that `g - delta = O_2(r^(-q))` and `K = O_1(r^(-1-q))` for some `q > (n-2)/2`, and `A > 0` need not be assumed: it follows.

**What it does not say.** With the area of the apparent horizon itself in place of `A` the bound fails, by examples of I. Ben-Dov (2004) that the paper cites. The case of equality is not treated on this page; OpenAI has a separate paper on it.

Source: OpenAI, *The spacetime Penrose inequality and enclosing area*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/The-spacetime-Penrose-inequality-and-enclosing-area-September-27-2026
