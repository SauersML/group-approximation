---
rg: 2
id: bounded-riesz-transforms-give-rectifiability
kind: claim
title: "If the Riesz transform of a regular measure is bounded, the measure lies to a large part on Lipschitz images, in every codimension (OpenAI)"
---
**ESTABLISHED (literature import)** by `bounded-riesz-transforms-rectifiability-via-openai`. The theorem is due to
OpenAI, [*Riesz transforms and uniform rectifiability in higher codimension*](https://github.com/openai/math/tree/main/preprints/Riesz-transforms-and-uniform-rectifiability-in-higher-codimension-September-24-2026), 24 September 2026.

**In plain words.** Spread mass over a set in space so that it looks `n`-dimensional at every scale. Is the set made of pieces of surfaces, or is it dust? One can test this with an integral that adds up the directions to all other points. If the test stays bounded, the set
contains large pieces of surfaces near every point and at every scale.

**Statement.** Let `d >= 4` and `2 <= n <= d - 2`. Let `mu` be a Radon measure on `R^d` with `mu(B(x, r))` between `r^n / c` and `c r^n` for all `x` in the support and all `r` up to its diameter. Suppose that the truncated Riesz transforms

```text
R_e f(x) = integral over |x - y| > e of (x - y)/|x - y|^(n + 1) f(y) d mu(y)
```

are bounded on `L^2(mu)` with one bound for all `e > 0`. Then `mu` is uniformly `n`-rectifiable: there are `theta > 0` and `M` such that each ball `B(x, r)` as above contains a piece of mass at least `theta r^n` that lies in the image of a ball of radius `r` in `R^n` under a map
with Lipschitz constant `M`. The numbers `theta` and `M` depend only on `d`, `n` and the given bounds.

**History, as told in the paper.** This is a question of David and Semmes. It was known for `n = 1` (Mattila, Melnikov and Verdera in the plane, and by curvature methods in all dimensions) and for `n = d - 1` (Nazarov, Tolsa and Volberg). With a stronger hypothesis, on the variation of
the truncations, Mas and Tolsa had all `n`.

**What it gives us.** No page here depends on it yet.
