---
rg: 2
id: one-phase-bernoulli-critical-dimension-is-seven-via-openai
kind: route
title: "OpenAI: the critical dimension for one-phase Bernoulli minimizers"
target: one-phase-bernoulli-critical-dimension-is-seven
requires: []
---
**By citation.** OpenAI, [*The critical dimension for one-phase Bernoulli minimizers*](https://github.com/openai/math/tree/main/preprints/The-critical-dimension-for-one-phase-Bernoulli-minimizers-September-24-2026), 24 September 2026, Theorem 1.1 for part 1 and Corollary 1.2 for part 2.

- "The upper bound is the standard dimension-reduction consequence of the critical dimension, and sharpness follows by taking Cartesian products of the De Silva-Jerison cone with Euclidean space."
- "Our main result answers positively the critical-dimension question".

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/367.md)): only that there is an example in dimension seven (known before), not the theorem for `n <= 6`. We did not run it. The proof for `n <= 6` rests on a long calculation with exact fractions (Section 6 and Appendix A); programs for it come with the paper, and we did not run them.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
