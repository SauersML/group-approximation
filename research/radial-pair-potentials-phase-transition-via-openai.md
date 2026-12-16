---
rg: 2
id: radial-pair-potentials-phase-transition-via-openai
kind: route
title: "OpenAI: temperature singularities for two radial pair potentials in the continuum"
target: radial-pair-potentials-can-have-a-phase-transition
requires: []
---
**By citation.** OpenAI, [*A radial continuum phase transition with algebraic decay*](https://github.com/openai/math/tree/main/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026), 24 September 2026, Theorem 1.1, which is part 1. Part 2 is Theorem 1.1 of
OpenAI, [*A continuum temperature singularity for a radial pair potential*](https://github.com/openai/math/tree/main/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026), 24 September 2026, with conditions (i) to (iv) there.

- First paper: "It is an existence result for the constructed infinite-range interaction, with no identification of its phases as conventional fluid phases."
- Second paper: "It does not assert a transition for the ordinary 12-6 Lennard-Jones potential".

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/228.md)): both theorems; for part 2 the page does not mention the interval of distances on which the potential is negative. We did not run it.

**What we checked.** The statements, in the two papers themselves (PDFs at commit `d8a83e9` of openai/math, read on
2026-12-16). The proofs were not read here.
