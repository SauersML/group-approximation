---
rg: 2
id: number-of-totients-asymptotic-formula-via-openai
kind: route
title: "OpenAI: an asymptotic formula for the number of totients"
target: number-of-totients-has-an-asymptotic-formula
requires: []
---
**By citation.** OpenAI, [*An asymptotic formula for the number of totients*](https://github.com/openai/math/tree/main/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026), 25 September 2026, Theorem 2.1, with formulas (2.1) to (2.8), and Theorem 2.2 for the smallest preimages.

- "The factor" `x G_m / log x` "is Ford's counting scale. The following theorem resolves its bounded multiplicative uncertainty".
- "No regularity of" the function `A` "is asserted or needed."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/024.md)): the asymptotic formula, the limit of `V(cx)/V(x)`, and the counts for smallest preimages. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
