---
rg: 2
id: block-sensitivity-above-sensitivity-squared-via-openai
kind: route
title: "OpenAI: a superquadratic separation between sensitivity and block sensitivity"
target: block-sensitivity-can-exceed-sensitivity-squared
requires: []
---
**By citation.** OpenAI, [*A superquadratic separation between sensitivity and block sensitivity*](https://github.com/openai/math/tree/main/preprints/A-superquadratic-separation-between-sensitivity-and-block-sensitivity-September-25-2026), 25 September 2026.

- Theorem 1.1: "For every real C > 0, there are a positive integer n and a nonconstant total Boolean function f: {0, 1}^n -> {0, 1} such that bs(f) > C s(f)^2."
- Corollary 4.3 has the fixed exponent larger than two.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/132.md)): both statements. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
