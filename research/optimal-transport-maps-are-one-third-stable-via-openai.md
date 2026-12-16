---
rg: 2
id: optimal-transport-maps-are-one-third-stable-via-openai
kind: route
title: "OpenAI: sharp one-third stability of Brenier maps"
target: optimal-transport-maps-are-one-third-stable
requires: []
---
**By citation.** OpenAI, [*Sharp One-Third Stability of Brenier Maps*](https://github.com/openai/math/tree/main/preprints/Sharp-One-Third-Stability-of-Brenier-Maps-September-25-2026), 25 September 2026, Theorem 1.1; the counterexamples are in Proposition 2.2, an explicit constant in Corollary 6.2 (other places in the paper call both of them theorems).

- "The constant is independent of atom count, positive atom masses, site separation, and density bounds."
- "Neither smoothness nor strict convexity of K is required, and Y need not be convex."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/374.md)): both parts of the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
