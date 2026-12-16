---
rg: 2
id: cubic-gauss-sums-over-primes-are-biased
kind: claim
title: "The sum of the normalized cubic Gauss sums over the primary primes of Z[omega] of norm at most X is asymptotically a positive constant times X^(5/6)/log X (OpenAI, without any unproved hypothesis)"
---
**ESTABLISHED (literature import)** by `cubic-gauss-sums-over-primes-are-biased-via-openai`. The theorem is due to
OpenAI, [*An unconditional first moment for cubic Gauss sums*](https://github.com/openai/math/tree/main/preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026), 25 September 2026.

**In plain words.** For a prime `p` that is one more than a multiple of three, Kummer looked at the sum of the numbers `exp(2 pi i x^3/p)` over all `x` modulo `p`. It is real and lies between `-2 sqrt(p)` and `2 sqrt(p)`. In Kummer's tables positive values came more often. Call this sum `S_p`. The average of `S_p/(2 sqrt(p))` over the primes `p <= X` tends to zero for large `X`, but the sum of these numbers still grows: Patterson predicted how
fast, and a formula of the predicted form is now proved. It is about the sum of the values and does not say how often they are positive.

**Statement.** Let `omega = exp(2 pi i/3)`, and call an element of `Z[omega]` primary if it is `1` modulo `3`. For a primary prime `q` with norm `N(q)` let `G(q)` be `N(q)^(-1/2)` times the sum over `v` modulo `q` of `(v/q)_3 exp(2 pi i Tr(v/q))`, where `(v/q)_3` is the cubic residue symbol. Then, for `X` to infinity,

`sum over primary primes q with N(q) <= X of G(q) = (6/5) c X^(5/6)/log X + o(X^(5/6)/log X)`, with `c = (2 pi)^(2/3)/(3 Gamma(2/3))`.

For Kummer's sums `S_p` this means that the sum of `S_p/(2 sqrt(p))` over the primes `p <= X` with `p = 1` modulo `3` is asymptotically `(2 pi)^(2/3)/(5 Gamma(2/3))` times `X^(5/6)/log X`.

**History, as told in the paper.** Heath-Brown and Patterson proved that the numbers `G(q)` are equally distributed on the unit circle. Patterson predicted the surplus in 1978. Heath-Brown had the upper bound `X^(5/6 + e)` for every `e > 0` without hypotheses. Dunn and Radziwill proved a smoothed form of the asymptotic formula under the generalized Riemann hypothesis for Hecke L-functions; one of their unconditional formulas is an input here.

**What it gives us.** No page here depends on it yet.

**Not said.** The error term is only `o` of the main term. Patterson also predicted that the sums of the powers `G(q)^k` are smaller for every `k` other than `0, 1, -1`; the paper has this for `k` not divisible by three, not for nonzero multiples of three.
