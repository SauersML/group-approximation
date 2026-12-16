---
rg: 2
id: quantum-heisenberg-ferromagnet-magnetizes-via-openai
kind: route
title: "OpenAI: spontaneous magnetization in the quantum Heisenberg ferromagnet"
target: quantum-heisenberg-ferromagnet-magnetizes
requires: []
---
**By citation.** OpenAI, [*Spontaneous magnetization in the quantum Heisenberg ferromagnet*](https://github.com/openai/math/tree/main/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026), 24 September 2026, Theorem 1.1.

The theorem says that "for every finite" inverse temperature from some number on "the dynamics associated with (1.1) has a translation-invariant" KMS state with the bound `S/4` for the third component of the spin at the origin. Here (1.1) is the energy with coupling one and free boundary; each pair of
neighbours is counted once.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/271.md)): the theorem, and that the evolutions in finite volume converge to the one in infinite volume. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
