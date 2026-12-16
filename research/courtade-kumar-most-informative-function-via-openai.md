---
rg: 2
id: courtade-kumar-most-informative-function-via-openai
kind: route
title: "OpenAI: sharp binary-information contraction on the discrete cube"
target: courtade-kumar-most-informative-boolean-function
requires: []
---
**By citation.** OpenAI, [*Sharp binary-information contraction on the discrete cube*](https://github.com/openai/math/tree/main/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026), 24 September 2026, Corollary 1.2 for the statement on functions and Theorem 1.1 for the stronger one.

- After Corollary 1.2: "This is the Courtade-Kumar conjecture."
- Theorem 1.1 is stated with `I(T u) <= psi(|r| psi^(-1)(I(u)))`, where `r = 1 - 2e` and `psi(s) = log 2 - H(s)`, with `H(s)` the entropy of a random sign of mean `s`. The target says the same in words.
- On the others: "Recent preprints announce proofs of the Courtade-Kumar conjecture by several routes."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/119.md)): both statements. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
