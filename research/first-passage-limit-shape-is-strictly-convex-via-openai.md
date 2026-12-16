---
rg: 2
id: first-passage-limit-shape-is-strictly-convex-via-openai
kind: route
title: "OpenAI: strict convexity and differentiability of the exponential first-passage limit shape"
target: first-passage-limit-shape-is-strictly-convex
requires: []
---
**By citation.** OpenAI, [*Strict convexity and differentiability of the planar exponential first-passage limit shape*](https://github.com/openai/math/tree/main/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026), 24 September 2026, Theorem 1.1 (The exponential limit shape) and Theorem 1.2 (Differentiability for Gamma weights).

"Theorem 1.2 does not assume strict convexity. The proof of strict convexity in Part II uses the exponential law and is independent of the differentiability proof."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/212.md)): the differentiability, for all Gamma laws. "Strict convexity is outside these selected differentiability statements." We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
