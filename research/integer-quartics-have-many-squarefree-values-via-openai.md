---
rg: 2
id: integer-quartics-have-many-squarefree-values-via-openai
kind: route
title: "OpenAI: squarefree values of quartics and power-free values of polynomials"
target: integer-quartics-have-many-squarefree-values
requires: []
---
**By citation.** OpenAI, [*Squarefree values of quartics and power-free values of polynomials*](https://github.com/openai/math/tree/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026), 24 September 2026, Theorem 1.1, and Corollary 1.2 for all degrees.

- "For quartics this is a squarefree-value density theorem."
- "No primitivity or sign condition on the leading coefficient is required."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/020.md)): the statement for every `d >= 4`. We did not run it. A small finite part of the proof in the paper (the choice of parameters in Section 10) is checked by a program that is printed in Appendix A; we did not run it either.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
