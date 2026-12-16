---
rg: 2
id: constant-depth-quantum-circuits-miss-parity-via-openai
kind: route
title: "OpenAI: parity is not in QAC0 (two proofs)"
target: constant-depth-quantum-circuits-miss-parity
requires: []
---
**By citation.** OpenAI, [*Product-projection localization and the QAC0 parity lower bound*](https://github.com/openai/math/tree/main/preprints/Product-projection-localization-and-the-QAC0-parity-lower-bound-September-24-2026), 24 September 2026, Theorem 1. The same statement is Theorem 1.1 of
OpenAI, [*Regular trajectories, pruning and quantum parity*](https://github.com/openai/math/tree/main/preprints/Regular-trajectories-pruning-and-quantum-parity-September-24-2026), 24 September 2026.

- First paper: the theorem "resolves positively the conjecture" that parity is not in QAC0, "with bounded error, polynomially many ancillas, and only a measured output required."
- The remark on fan-out is in the second paper, Section 1.1: "This also excludes Moore's original formulation, in which the ancillary qubits must be restored to zero".

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/274.md)): the theorem. The scope page names both papers; it has the main tool of the first one (localization), but says that the main tools of the second one are "not separate formalized statements here". We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
