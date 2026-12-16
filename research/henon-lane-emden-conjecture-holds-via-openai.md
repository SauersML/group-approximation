---
rg: 2
id: henon-lane-emden-conjecture-holds-via-openai
kind: route
title: "OpenAI: the subcritical Henon-Lane-Emden conjecture"
target: henon-lane-emden-conjecture-holds
requires: []
---
**By citation.** OpenAI, [*The Subcritical Hénon–Lane–Emden Conjecture*](https://github.com/openai/math/tree/main/preprints/The-Subcritical-Henon-Lane-Emden-Conjecture-September-24-2026), 24 September 2026, Theorem 1.1, Corollary 1.2 (Unweighted Lane-Emden conjecture) and Corollary 6.2 (the exact condition).

- "No radial symmetry, boundedness, integrability, finite energy, stability, or growth or decay condition at infinity is required."
- "In particular, positivity at the origin is part of the hypothesis, but differentiability there is not."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/370.md)): the theorem on nonexistence, with and without weights; "The critical equality case is not included." We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
