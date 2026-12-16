---
rg: 2
id: harmonic-functions-outnumber-flat-ones-via-openai
kind: route
title: "OpenAI: counterexamples to the integer-degree comparison for harmonic functions"
target: harmonic-functions-can-outnumber-the-flat-ones
requires: []
---
**By citation.** OpenAI, [*A counterexample to integer-degree harmonic dimension comparison*](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026), 25 September 2026, Theorem 1.1, for part 1, and
OpenAI, [*A Three-Dimensional Counterexample to Integer-Degree Harmonic Dimension Comparison*](https://github.com/openai/math/tree/main/preprints/A-Three-Dimensional-Counterexample-to-Integer-Degree-Harmonic-Dimension-Comparison-September-26-2026), 26 September 2026, Theorem 1.1, for part 2.

- Part 1: "The exact finite spectral selection in Appendix A permits the choices n = 16 and k = 50000."
- Part 2: "The metric is chosen after k and may depend on it." By Corollary 1.2 the metric can be as close to the flat one as one likes, for `c < 9/4`.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/361.md)): part 1, with `n = 16` and `k = 50000`, not part 2. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
