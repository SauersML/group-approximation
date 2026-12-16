---
rg: 2
id: brennan-conjecture-on-conformal-maps-via-openai
kind: route
title: "OpenAI: Brennan's conjecture"
target: brennan-conjecture-on-conformal-maps
requires: []
---
**By citation.** OpenAI, [*Brennan's conjecture and sharp inverse-square integral means*](https://github.com/openai/math/tree/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026), 24 September 2026, Theorem 1.1 (Brennan's conjecture and inverse-square means) and Corollary 1.2, and
OpenAI, [*A strict inverse-first-power bound for univalent functions*](https://github.com/openai/math/tree/main/preprints/A-strict-inverse-first-power-bound-for-univalent-functions-September-24-2026), 24 September 2026, Theorem 1.1, for the second paper.

- The theorem also has a bound for the means of `|h'|^(-2)` over circles, for all injective holomorphic maps `h` of the disk with `h(0) = 0` and `h'(0) = 1`: at most a constant times `(1 - r)^(-1 - e)`, for every `e > 0` with one constant for all `h`.
- Corollary 1.2 shows with the Koebe function that the interval is sharp.
- "The proof gives existence of a positive gap but does not evaluate it numerically" (second paper).

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/072.md)): the interval, that it is sharp, the bound for the means of `|h'|^(-2)`, and the result of the second paper. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
