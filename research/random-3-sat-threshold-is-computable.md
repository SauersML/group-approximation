---
rg: 2
id: random-3-sat-threshold-is-computable
kind: claim
title: "The satisfiability threshold of random 3-SAT is a computable real number, and for every fixed k >= 3 the number of random k-clauses until a formula is unsatisfiable has variance of order n (OpenAI)"
distinct_from:
  random-k-sat-has-a-threshold-for-every-k: "That page is the existence of the threshold for every k. This one says that it is computable for k = 3 and how much the transition fluctuates."
---

**ESTABLISHED (literature import)** by `random-3-sat-threshold-is-computable-citation`. The result is OpenAI's, not ours.

A random `k`-clause on `n` variables has `k` different variables, chosen uniformly, each negated or not with probability one half. Clauses are chosen independently, with repetition allowed.

**Theorem.** There is a number `t` with `0 < t < infinity` such that a formula of `floor(c n)` random 3-clauses is satisfiable with probability tending to 1 if `c < t` and to 0 if `c > t`. One Turing machine gives, for every input `r = 1, 2, 3, ...`, a rational number at distance at most `2^(-r)` from `t`.

**Fluctuations.** Let `H_n` be the least `m` such that the first `m` clauses of a random sequence cannot be satisfied together. For every fixed `k >= 3` the variance of `H_n` lies between two positive multiples of `n` for all large `n`, with constants that depend on `k`:

- for `k >= 4` by [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/tree/main/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026), 27 September 2026,
- for `k = 3` by [*Linear Variance of the Random 3-SAT Hitting Time*](https://github.com/openai/math/tree/main/preprints/Linear-Variance-of-the-Random-3-SAT-Hitting-Time-October-5-2026), 5 October 2026.

**What it does not say.** The threshold is not evaluated and not shown to be the predicted number, and no bound for the time of the computation is stated.

Source: OpenAI, *Computing the Random 3-SAT Threshold*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Computing-the-Random-3-SAT-Threshold-September-27-2026
