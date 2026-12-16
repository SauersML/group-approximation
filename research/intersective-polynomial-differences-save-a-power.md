---
rg: 2
id: intersective-polynomial-differences-save-a-power
kind: claim
title: "A set of integers in {1,...,N} without nonzero differences of the form h(n), h intersective of degree k >= 2, has at most C_h N^(1-c_k) elements (OpenAI)"
---

**ESTABLISHED (literature import)** by `intersective-polynomial-differences-save-a-power-citation`. The result is OpenAI's, not ours.

A polynomial `h` with integer coefficients is called intersective if for every integer `q >= 1` some integer `t` satisfies `h(t) = 0` modulo `q`.

**Theorem.** For every `k >= 2` there is a number `c_k` in `(0,1)` with this property. Let `h` be an intersective polynomial of degree `k` with positive leading coefficient. There are `C_h` and `N_h` such that for every `N >= N_h` and every subset `A` of `{1, ..., N}` for which no difference of two elements is a nonzero value `h(n)` with `n = 1, 2, 3, ...`:

    |A|  <=  C_h N^(1 - c_k).

**Prime arguments:** [*A Power Saving for Polynomial Differences at Prime Arguments*](https://github.com/openai/math/tree/main/preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026), 5 October 2026. Let `h` have degree at least 2, positive leading coefficient, and for every `q >= 1` a root modulo `q` that is prime to `q`. There are `c_h > 0` and `C_h` such that every subset `A` of `{1, ..., N}` for which no difference of two
elements is a nonzero value `h(p)` at a prime `p` has at most `C_h N^(1 - c_h)` elements, for every `N`.

**What it does not say.** In the first theorem the exponent depends on the degree only, in the second on the polynomial. No value of either is given on this page.

Source: OpenAI, *A power saving for intersective polynomial differences with an exponent depending only on the degree*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-power-saving-for-intersective-polynomial-differences-with-an-exponent-depending-only-on-the-degree-October-5-2026
