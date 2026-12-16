---
rg: 2
id: generalized-star-height-is-at-most-three-via-openai
kind: route
title: "OpenAI: finite monoid computations with three levels of stars"
target: generalized-star-height-is-at-most-three
requires: []
---
**By citation.** OpenAI, [*Generalized Star Height at Most Three*](https://github.com/openai/math/tree/main/preprints/Generalized-Star-Height-at-Most-Three-September-25-2026), 25 September 2026, Theorem 1.1.

> For every finite alphabet Sigma and every regular language L in Sigma^*, h_Sigma(L) <= 3.

Here `h_Sigma(L)` is the least height of a generalized regular expression over `Sigma` that defines `L`. This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/134.md)): the bound three. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
