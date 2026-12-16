---
rg: 2
id: simplices-maximize-the-isotropic-constant
kind: claim
title: "Among all convex bodies of a given dimension exactly the simplices have the largest isotropic constant (OpenAI)"
---

**ESTABLISHED (literature import)** by `simplices-maximize-the-isotropic-constant-citation`. The result is OpenAI's, not ours.

For a convex body `K` in `R^n` let `S_K` be the covariance matrix of the uniform distribution on `K` and `L_K = (det S_K / |K|^2)^(1/(2n))` its isotropic constant.

**Theorem.** For every `n >= 1` and every convex body `K` in `R^n`

    L_K  <=  (n!)^(1/n) / ((n+1)^((n+1)/(2n)) sqrt(n+2)),

with equality if and only if `K` is a simplex.

**Theorem.** For every `m >= 1` and every log-concave probability density `f` on `R^m` the entropy `h(f) = - integral f log f` satisfies `h(f) >= m + (1/2) log det Cov(f)`. Equality holds exactly for the images of `m` independent exponential variables of mean one under invertible affine maps.

**What it gives us.**

- By a theorem of B. Klartag (2018), as the paper says, the first theorem implies `|K| |K^o| >= (n+1)^(n+1) / (n!)^2` for every convex body `K` with 0 in its interior and its polar `K^o`: the Mahler inequality for bodies that need not be symmetric.

**What it does not say.** Nothing is said about the largest value among symmetric bodies.

Source: OpenAI, *A sharp entropy bound and the simplex inequality for isotropic constants*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-sharp-entropy-bound-and-the-simplex-inequality-for-isotropic-constants-October-5-2026
