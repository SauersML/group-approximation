---
rg: 2
id: mixing-gives-pointwise-multiple-averages
kind: claim
title: For a mixing transformation the averages of f_1(T^k x)...f_n(T^{nk} x) converge almost everywhere to the product of the integrals (OpenAI)
---

**ESTABLISHED (literature import)** by `mixing-gives-pointwise-multiple-averages-citation`. The result is OpenAI's, not ours.

Let `T` be an invertible measure-preserving transformation of a probability space `(X, mu)` that is mixing: `mu(A and T^-r B) -> mu(A)mu(B)` as
`|r| -> infinity`, for all measurable `A, B`. Then for every `n >= 2` and all bounded measurable functions `f_1, ..., f_n`

    (1/N) sum over k = 1..N of f_1(T^k x) f_2(T^(2k) x) ... f_n(T^(nk) x)  ->  (integral of f_1) ... (integral of f_n)

for almost every `x`, as `N -> infinity` through all integers. No rate of mixing is needed and the space need not be standard.

**Three factors along any three speeds.** [*Triple ergodic averages with distinct integer slopes*](https://github.com/openai/math/tree/main/preprints/Triple-ergodic-averages-with-distinct-integer-slopes-October-4-2026), 4 October 2026: let `T` be mixing as above, let `l_1, l_2, l_3` be pairwise distinct nonzero integers, of either sign, and let `f_1, f_2, f_3` be bounded and measurable. Then

    (1/N) sum over k = 1..N of f_1(T^(l_1 k) x) f_2(T^(l_2 k) x) f_3(T^(l_3 k) x)  ->  (integral of f_1) (integral of f_2) (integral of f_3)

for almost every `x`, as `N -> infinity` through all integers.

**What it gives us.**

- It applies inside group actions. If a countable group `G` acts mixingly on a probability space, then every element
  `g` of infinite order is a mixing transformation (for Bernoulli shifts the result below was known before). So the averages along `g^k, g^(2k), ..., g^(nk)` converge at almost every point.
- For a countable family of functions almost every point serves for all tuples from the family at once: along its orbit the averages over the times `k, 2k, ..., nk` have the limit that independence would give.
- The proof for all `n` rests on a companion paper of OpenAI, by which mixing implies mixing of every order (Rokhlin's problem).

**What it does not say.** For transformations that are only ergodic or weakly mixing, pointwise convergence for all `n` is not claimed. In mean square it was known for all systems (Host and Kra, 2005).

Source: OpenAI, *Pointwise Multiple Ergodic Averages for Mixing Transformations*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Pointwise-Multiple-Ergodic-Averages-for-Mixing-Transformations-October-4-2026
