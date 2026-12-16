---
rg: 2
id: integers-need-exponentially-large-tiles
kind: claim
title: Any m integers lie in a tile of Z of size at most 2^(m-1); this is sharp for m up to 5, and for all m given the Coven-Meyerowitz conjecture
distinct_from:
  tile-sizes-in-abelian-groups: that gives the upper bound and a sharp example in cyclic p-groups; this is about sharpness in the integers, where all primes compete.
---

A finite set `T` of integers is a *tile* if `Z` is a disjoint union of translates of `T`.

## Statement

Any `m` integers lie in a tile with at most `2^{m−1}` elements. In the other direction, let `m ≥ 2`, let `M` be the product of all primes up to `2^{m−1}`, and

    F_m = {1, M, M^2, …, M^{m−1}}.

1. Every tile that contains `F_m` and satisfies condition (T2) of Coven and Meyerowitz has at least `2^{m−1}` elements. In particular this holds for every tile whose size has at most two different prime factors.
2. So for `m ≤ 5` the bound `2^{m−1}` is best possible.
3. If the Coven–Meyerowitz conjecture holds, that is, if every tile satisfies (T2), then `2^{m−1}` is best possible for every `m`.
4. So a tile around some `F_m` with fewer than `2^{m−1}` elements would disprove the conjecture.

**(T2).** Let `S_T` be the set of prime powers `s > 1` such that the cyclotomic polynomial `Φ_s(x)` divides `T(x) = Σ_{t ∈ T} x^t` (shift `T` to nonnegative integers first). (T2) says: if `s_1, …, s_k ∈ S_T` are powers of different primes, then `Φ_{s_1⋯s_k}` divides `T(x)`.

**Status of the conjecture.** Coven and Meyerowitz proved (T2) for all tiles whose size has at most two prime factors ([arXiv math/9802122](https://arxiv.org/abs/math/9802122), Theorem B2). A preprint of September 2026 states it for all of them: "Every finite set A ⊆ Z that tiles Z by translations satisfies T2" (J. Prajapati, [arXiv 2609.22280](https://arxiv.org/abs/2609.22280), Theorem 1, with a companion Lean file). We read its abstract and main theorem, not its proof. So, given that preprint, `2^{m−1}` is best possible for every `m`. Statements 1 and 2 do not use it.

**In words.** In a free group of rank at least 2, `m + 2` elements are enough (`general-type-hyperbolic-actions-are-monotileable`, from its proof). In the integers each new element can double the price: this is proved up to five elements, and beyond that given the conjecture.
