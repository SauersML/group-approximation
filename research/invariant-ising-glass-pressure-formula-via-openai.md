---
rg: 2
id: invariant-ising-glass-pressure-formula-via-openai
kind: route
title: "OpenAI: the pressure of orthogonally invariant Ising spin glasses at every temperature"
target: orthogonally-invariant-ising-glass-pressure-formula
requires: []
---
**By citation.** OpenAI, [*All-temperature pressure for orthogonally invariant Ising spin glasses*](https://github.com/openai/math/tree/main/preprints/All-temperature-pressure-for-orthogonally-invariant-Ising-spin-glasses-September-25-2026), 25 September 2026, Theorem 1.1 (Limiting pressure), with formulas (1.1) to (1.9); Corollary 7.5 (largest energy), Corollary 7.6 (Gaussian patterns) and Theorem 8.1 (Magnetic-field extension).

- "No density or nonzero-variance assumption is imposed on" the limit law.
- "The rigorous pressure formulas in [5, 12, 11] impose high-temperature conditions."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/234.md)): the formula in expectation and almost surely, the version with external fields, the limit for the ground state and the case of Gaussian patterns. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
