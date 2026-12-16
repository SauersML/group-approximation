---
rg: 2
id: irrationality-exponent-of-pi-is-two-via-openai
kind: route
title: "OpenAI: the irrationality exponent of pi"
target: irrationality-exponent-of-pi-is-two
requires: []
---
**By citation.** OpenAI, [*The irrationality exponent of pi is 2*](https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026), 24 September 2026.

- Theorem 1.1: "The irrationality exponent of pi is 2. More precisely, for every real v > 2, there is an integer Q(v) such that" the inequality of the target holds. (The paper writes the Greek letter nu for `v`.)
- Corollary 1.2: "The classical Flint-Hills series converges." Corollary 5.2 has the general series.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/017.md)): Theorem 1.1, not the consequence for the series. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
