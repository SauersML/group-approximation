---
rg: 2
id: exponential-time-hypothesis-is-false
kind: claim
title: For each fixed k the satisfying assignments of a k-CNF in n variables can be counted in time 2^(o(n)), so the Exponential Time Hypothesis is false (OpenAI)
---

**ESTABLISHED (literature import)** by `exponential-time-hypothesis-is-false-citation`. The result is OpenAI's, not ours.

For every fixed `k >= 2` there is a deterministic algorithm that counts the satisfying assignments of a `k`-CNF formula with `n >= 20` variables and `m` clauses in

    (n+m)^C * 2^(C n log log n / sqrt(log n))

bit operations and polynomial space, where `C` depends only on `k`. For `k = 3` this decides 3-SAT in time `2^(o(n))` times a polynomial, and refutes the Exponential Time
Hypothesis of Impagliazzo and Paturi.

**What it gives us.**

- Lower bounds that were proved "under ETH" have lost this basis. The reductions behind them stay valid, and some of the bounds also follow from weaker hypotheses that are not refuted, for example that 3-SAT
  has no algorithm with time `2^(O(n^(1-e)))` for any `e > 0`. A page that uses such a bound has to say which hypothesis it needs. NP-hardness itself is not touched.
- On graphs with `v` vertices, independent sets and, for each fixed `q`, proper `q`-colourings can be counted in time `2^(o(v))` (a corollary there).
- For our own searches with SAT solvers nothing changes in practice: the exponent is divided only by about the square root of `log n`.

**What it does not say.** It does not give P = NP, and no polynomial algorithm for 3-SAT. The running time is still larger than every polynomial.

Source: OpenAI, *The Exponential Time Hypothesis is False*, 25 October 2026, https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026
