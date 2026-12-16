---
rg: 2
id: laughlin-state-has-a-spectral-gap-via-openai
kind: route
title: "OpenAI: the spherical Laughlin spectral gap for the full V_1 interaction"
target: laughlin-state-has-a-spectral-gap
requires: []
---
**By citation.** OpenAI, [*A Fock-space inequality and the Laughlin spectral gap*](https://github.com/openai/math/tree/main/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026), 24 September 2026, Theorem 1.1 for part 1 and Corollary 1.2 for part 2.

- "The threshold" for `Q` in the theorem "is independent of particle number."
- Each pair of particles counts with coefficient one.
- That the kernel in part 2 is a line was known; the paper proves it again in Lemma 6.2.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/269.md)): both parts. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
