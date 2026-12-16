---
rg: 2
id: metric-entropy-duality-fails
kind: claim
title: "Covering numbers of convex bodies and of their polars are not comparable with universal constants (OpenAI)"
---
**ESTABLISHED (literature import)** by `metric-entropy-duality-fails-via-openai`. The theorem is due to
OpenAI, [*Counterexamples to the duality conjecture for metric entropy*](https://github.com/openai/math/tree/main/preprints/Counterexamples-to-the-duality-conjecture-for-metric-entropy-September-24-2026), 24 September 2026.

**In plain words.** How many copies of a body `L` are needed to cover a body `K`? Every symmetric convex body has a mirror image in the dual
space, its polar. Pietsch asked whether covering `K` by `L` is about as hard as covering the polar of `L` by the polar of `K`, with
constants that do not depend on the dimension. It is not.

**Statement.** Let `N(A, B)` be the least number of translates of `B` that cover `A`. For all `a, b >= 1` there are a dimension `n` and a
convex body `K` in `R^n`, symmetric about the origin, such that for the cube `L = [-1, 1]^n`

```text
log N(K, L)  >  b log N(L°, (1/a) K°).
```

So the duality conjecture for metric entropy is false in general.

**History, as told in the paper.** The problem goes back to Pietsch (1972). It is true if one of the bodies is an ellipsoid (Artstein, Milman
and Szarek). For general bodies there are comparisons with errors that depend on the dimension: Koenig and Milman, and E. Milman with
logarithmic losses. For a stronger form of packing there is a duality with universal constants (Artstein, Milman, Szarek and
Tomczak-Jaegermann). The same authors announced duality for covering numbers if the K-convexity constant of the space is bounded, with
constants that depend on this bound.

**What it gives us.** No page here depends on it yet.

**Not said.** The dimension grows with `a` and `b`, and the paper asserts nothing about a fixed dimension. Our remark: for each fixed
dimension there are constants, by the comparison of Koenig and Milman.
