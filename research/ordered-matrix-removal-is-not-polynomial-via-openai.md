---
rg: 2
id: ordered-matrix-removal-is-not-polynomial-via-openai
kind: route
title: "OpenAI: polynomial removal fails for ordered binary matrices"
target: ordered-matrix-removal-is-not-polynomial
requires: []
---
**By citation.** OpenAI, [*Polynomial removal fails for ordered binary matrices*](https://github.com/openai/math/tree/main/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026), 25 September 2026, Theorem 1.1.

> Consequently, no positive constants c, C give a polynomial removal bound for this fixed H.

The theorem has the examples with the numbers in the target. Entries may be changed in both directions.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/190.md)): the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
