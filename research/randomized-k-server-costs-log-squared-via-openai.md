---
rg: 2
id: randomized-k-server-costs-log-squared-via-openai
kind: route
title: "OpenAI: squared-logarithmic randomized k-server on arbitrary metrics"
target: randomized-k-server-costs-log-squared
requires: []
---
**By citation.** OpenAI, [*Squared-logarithmic randomized k-server on arbitrary metrics*](https://github.com/openai/math/tree/main/preprints/Squared-logarithmic-randomized-k-server-on-arbitrary-metrics-September-24-2026), 24 September 2026, Theorem 1.1, for part 1, and
OpenAI, [*Uniform computation of the squared-logarithmic k-server bound*](https://github.com/openai/math/tree/main/preprints/Uniform-computation-of-the-squared-logarithmic-k-server-bound-September-24-2026), 24 September 2026, Theorem 1.1, for part 2.

- Part 1: "The constant C is independent of every property of the metric." The number `B` may depend on the metric space, on `k` and on the start, but not on the requests. "The same policy serves all finite sequences and horizons."
- Part 2: "no bound on the size of" the additive number "is imposed."
- The lower bound is cited in the first paper as Theorem 11 and Proposition 8 of Bubeck, Coester and Rabani. We did not open that paper.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/110.md)): both parts, not the lower bound. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
