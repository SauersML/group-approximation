---
rg: 2
id: perfect-matchings-have-no-small-semidefinite-lift
kind: claim
title: "Every exact semidefinite description of the perfect matching polytope of K_n has size at least 2^(cn) (OpenAI)"
---

**ESTABLISHED (literature import)** by `perfect-matchings-have-no-small-semidefinite-lift-citation`. The result is OpenAI's, not ours.

The positive semidefinite rank of a nonnegative matrix `A` is the least `r` such that `A_(i,j) = trace(F_i G_j)` with real symmetric positive semidefinite `r x r` matrices `F_i, G_j`. For even `n >= 4` and `0 <= t <= 1` let `A_n(t)` be the matrix with a row for every odd set `U` of vertices of `K_n`, a column for every perfect
matching `M`, and entries `|M and d(U)| - 1 + t`, where `d(U)` is the set of edges that leave `U`.

**Theorem.** There is `c > 0` such that for every fixed `0 < t < 1` and all even `n >= n_0(t)` the matrix `A_n(t)` has positive semidefinite rank at least `2^(cn)`.

**Corollary.** There is `c_0 > 0` such that for all large even `n` every representation of the convex hull of the perfect matchings of `K_n` as an affine image of an affine slice of the cone of positive semidefinite `r x r` matrices has `r >= 2^(c_0 n)`.

**What it does not say.** For `t = 1` the rank is at most `n(n-1)/2`, so the shift must be smaller than 1. The factorization must be exact: there are matrices close to `A_n(0)` in every entry whose rank is subexponential (Kaniewski, Lee and de Wolf).

Source: OpenAI, *Exponential PSD rank of positively shifted matching matrices*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026
