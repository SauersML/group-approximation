---
rg: 2
id: qaoa-reaches-the-sk-ground-state-energy-via-openai
kind: route
title: "OpenAI: QAOA attains the ground-state energy of the Sherrington-Kirkpatrick model"
target: qaoa-reaches-the-sk-ground-state-energy
requires: []
---
**By citation.** OpenAI, [*QAOA attains the SK ground-state energy in the thermodynamic-first limit*](https://github.com/openai/math/tree/main/preprints/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026), 25 September 2026, Theorem 1.1, with (1.1) to (1.4); regular graphs are in Corollary 1.2.

- "The argument gives no quantitative finite-size estimate, depth bound, or efficient procedure for choosing the angles."
- The first route of the proof uses another preprint of OpenAI, "Full support of the zero-temperature Sherrington-Kirkpatrick order parameter", 27 September 2026; a second route in the appendix does not.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/281.md)): only formulas for the optimal energy that the proof uses. The scope page says that the selected statement "does not itself assert convergence of QAOA circuit energies". We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
