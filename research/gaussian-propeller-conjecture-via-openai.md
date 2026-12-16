---
rg: 2
id: gaussian-propeller-conjecture-via-openai
kind: route
title: "OpenAI: the Gaussian propeller bound in every dimension"
target: gaussian-propeller-conjecture
requires: []
---
**By citation.** OpenAI, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/tree/main/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026), 24 September 2026, Theorem 1.1, with the example in Section 1.1.

- The theorem has the bound `9/(8 pi)` for every finite measurable partition. "Empty cells are allowed. The constant is sharp whenever d >= 2 and k >= 3".
- Theorem 6.1 has the hardness result that the target page mentions. "The separate Unique Games input is needed only for the hardness statement."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/096.md)): the bound, and that three sectors of equal angle reach it, not the consequences for Gaussian maxima and for clustering. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
