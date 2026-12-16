---
rg: 2
id: random-k-sat-threshold-for-every-k-via-openai
kind: route
title: "OpenAI: an alternative proof that random k-SAT has a limiting threshold"
target: random-k-sat-has-a-threshold-for-every-k
requires: []
---
**By citation.** OpenAI, [*A Limiting Satisfiability Threshold for Every Fixed Clause Size*](https://github.com/openai/math/tree/main/preprints/A-Limiting-Satisfiability-Threshold-for-Every-Fixed-Clause-Size-September-25-2026), 25 September 2026, Theorem 1.1.

> For every fixed integer k >= 3, there is a constant alpha_k in (0, infinity) such that, for independent proper uniformly signed k-clauses sampled with replacement,

the probability that a formula with `floor(c n)` clauses is satisfiable tends to `1` for `0 <= c < alpha_k` and to `0` for `c > alpha_k`. This is the target.

- On priority the paper says: "We credit Gaia Carenini [5] with priority for resolving the satisfiability conjecture. This paper gives an alternative proof". The report of Carenini is cited as the paper cites it; we have not opened it.
- On the dates: OpenAI's paper carries the date 25 September 2026, the report was published on 5 October 2026. OpenAI's list calls the report concurrent and gives Carenini the priority too.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/235.md)): the theorem, and that the threshold for `k = 3` is a computable number. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
