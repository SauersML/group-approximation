---
rg: 2
id: nonspectrahedral-hyperbolicity-cone-exists-via-openai
kind: route
title: "OpenAI: a counterexample to the geometric generalized Lax conjecture"
target: nonspectrahedral-hyperbolicity-cone-exists
requires: []
---
**By citation.** OpenAI, [*A nonspectrahedral hyperbolicity cone*](https://github.com/openai/math/tree/main/preprints/A-Nonspectrahedral-Hyperbolicity-Cone-September-24-2026), 24 September 2026.

- Theorem 1.1: "The polynomial (1.4) is homogeneous of degree 20 and hyperbolic with respect to e = (I_4, I_4, 0), with p(e) = 1. Its
  closed hyperbolicity cone K [...] is not spectrahedral."
- Corollary 1.2 has degree `16` with the same cone.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/095.md)): the example of degree 20. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
