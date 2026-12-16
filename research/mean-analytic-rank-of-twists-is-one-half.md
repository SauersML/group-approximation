---
rg: 2
id: mean-analytic-rank-of-twists-is-one-half
kind: claim
title: "The mean analytic rank of the quadratic twists of any elliptic curve over Q is 1/2 (OpenAI)"
distinct_from:
  goldfeld-density-conjecture-holds: "That page gives the densities of the analytic ranks 0 and 1. The mean does not follow from them alone, because a set of density zero can still contribute."
---

**ESTABLISHED (literature import)** by `mean-analytic-rank-of-twists-is-one-half-citation`. The result is OpenAI's, not ours.

Let `E` be an elliptic curve over `Q`. For a squarefree integer `d`, positive or negative, let `a(d)` be the order of vanishing at `s = 1` of the `L`-function of the quadratic twist `E^(d)`, and `r(d)` the rank of its group of rational points. All means are over the squarefree `d` with `0 < |d| <= Y`, for `Y` tending to infinity.

**Theorem.** The mean of `a(d)` tends to `1/2`.

**Corollary (ranks of the groups).** For every fixed real `t` the mean of `exp(t r(d))` tends to `(1 + e^t)/2`, and for every fixed integer `m >= 1` the mean of `r(d)^m` tends to `1/2`.

**Large analytic ranks are rare:** there are `C > 0` and `R_0`, depending on `E`, such that for every integer `R >= R_0` the upper limit of `(1/Y)` times the sum of `a(d)` over the `d` with `a(d) > R` is at most `C/R`.

**What it does not say.** The corollary is about the ranks of the groups only. For higher moments of the analytic rank nothing is said, and nothing for thin families, such as the values of a polynomial.

Source: OpenAI, *The mean analytic rank of quadratic twists of elliptic curves*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/The-mean-analytic-rank-of-quadratic-twists-of-elliptic-curves-October-6-2026
