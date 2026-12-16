---
rg: 2
id: multipoint-seshadri-constants-are-maximal
kind: claim
title: "On every smooth polarized complex projective variety of dimension n >= 2 the Seshadri constant at r very general points is (L^n/r)^(1/n) for all large r (OpenAI)"
distinct_from:
  nagata-conjecture-for-plane-curves-holds: "That page is about curves in the plane for every r >= 10. Here the variety is any smooth projective one, and r must be large in a way that is not explicit."
---

**ESTABLISHED (literature import)** by `multipoint-seshadri-constants-are-maximal-citation`. The result is OpenAI's, not ours.

Let `X` be a smooth integral projective variety of dimension `n`, `L` an ample line bundle on it, and `p_1, ..., p_r` distinct points. Their Seshadri constant is the infimum of `(L . C) / (mult_(p_1) C + ... + mult_(p_r) C)` over all integral curves `C` through at least one of the points. It is never larger than `(L^n / r)^(1/n)`.

**Theorem.** Let `X` be defined over the complex numbers and `n >= 2`. There is a number `r_0`, depending on `X` and `L`, such that for every `r >= r_0` the Seshadri constant is equal to `(L^n / r)^(1/n)` for all `r`-tuples of distinct points outside a countable union of proper closed subsets.

For `n >= 3` this is the paper named below. For `n = 2` it is [*Maximal Seshadri constants on arbitrary polarized surfaces*](https://github.com/openai/math/tree/main/preprints/Maximal-Seshadri-Constants-on-Arbitrary-Polarized-Surfaces-September-23-2026), 23 September 2026.

**Positive characteristic:** [*Maximal multipoint Seshadri constants in positive characteristic*](https://github.com/openai/math/tree/main/preprints/Maximal-multipoint-Seshadri-constants-in-positive-characteristic-October-5-2026), 5 October 2026. Over an algebraically closed field of positive characteristic, and for `n >= 2`, the same equality holds for all `r >= r_0(X,L)` at the generic `r`-tuple: its points are defined over the algebraic closure of
the function field of the space of `r`-tuples of distinct points.

**What it does not say.** The number `r_0` is not explicit. No single tuple of points is named for which equality holds. For the plane there is a sharper statement for all `r >= 10`: `nagata-conjecture-for-plane-curves-holds`.

Source: OpenAI, *Maximal Multipoint Seshadri Constants in Higher Dimensions*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Maximal-Multipoint-Seshadri-Constants-in-Higher-Dimensions-October-5-2026
