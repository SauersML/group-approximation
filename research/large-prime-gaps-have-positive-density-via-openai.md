---
rg: 2
id: large-prime-gaps-have-positive-density-via-openai
kind: route
title: "OpenAI: positive lower density of large prime gaps"
target: large-prime-gaps-have-positive-density
requires: []
---
**By citation.** OpenAI, [*Positive lower density of large prime gaps*](https://github.com/openai/math/tree/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026), 25 September 2026, Theorem 1.1 and Corollary 1.2.

"The density is ordinary lower density: the bound holds for every sufficiently large initial segment, and both constants may depend on the fixed threshold C."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/026.md)): only the consequence on `p_n/n`, not the theorem on the gaps. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
