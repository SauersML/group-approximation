---
rg: 2
id: real-littlewood-polynomials-can-be-ultraflat
kind: claim
title: "Polynomials with coefficients 1 and -1 can have almost constant modulus on the unit circle, for every large length (OpenAI)"
---

**ESTABLISHED (literature import)** by `real-littlewood-polynomials-can-be-ultraflat-citation`. The result is OpenAI's, not ours.

**Theorem.** For every `h` in `(0,1)` there is `N_0` such that for every `N >= N_0` there are signs `s_0, ..., s_(N-1)` in `{1,-1}` with

    (1 - h) sqrt(N)  <=  |s_0 + s_1 z + ... + s_(N-1) z^(N-1)|  <=  (1 + h) sqrt(N)      for all complex z with |z| = 1.

**What it gives us.**

- The merit factors of binary sequences are not bounded. Proof: with `c_k` the sum of `s_j s_(j+k)` over `j` the fourth power of the `L^4`-norm of the polynomial is `N^2 + 2 (c_1^2 + ... + c_(N-1)^2)`; by the theorem it is `(1 + o(1)) N^2`, so the merit factor
  `N^2 / (2 (c_1^2 + ... + c_(N-1)^2))` tends to infinity. OpenAI's list says the same and names R. Turyn's conjecture, which is false by this.
- In the group ring of the integers: the element `P` with coefficients 1 and -1 has `(1-h)^2 N <= P^* P <= (1+h)^2 N` as an operator on `l^2(Z)`, since `P^* P` acts as multiplication by `|P(z)|^2`.

**What it does not say.** The signs are chosen for each length anew, and no method to find them and no rate is given. The partial sums of one fixed power series with coefficients of modulus one cannot all be ultraflat (T. Erdelyi).

Source: OpenAI, *Ultraflat real Littlewood polynomials*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026
