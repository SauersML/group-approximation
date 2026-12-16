---
rg: 2
id: random-perceptrons-free-energy-formula-via-openai
kind: route
title: "OpenAI: the free energy of the Ising and of the spherical random perceptron"
target: random-perceptrons-have-a-free-energy-formula
requires: []
---
**By citation.** OpenAI, [*The free energy of the Ising random perceptron*](https://github.com/openai/math/tree/main/preprints/The-free-energy-of-the-Ising-random-perceptron-September-24-2026), 24 September 2026, Theorem 2.3 (Gaussian Ising perceptron), with Definitions 2.1 and 2.2, and Theorem 8.5 for random signs. The spherical case is Theorem 1 of
OpenAI, [*The free energy of the spherical random perceptron*](https://github.com/openai/math/tree/main/preprints/The-free-energy-of-the-spherical-random-perceptron-September-24-2026), 24 September 2026.
Part 3 is Theorem 2.2 of
OpenAI, [*The spherical perceptron with bi-orthogonally invariant disorder*](https://github.com/openai/math/tree/main/preprints/The-spherical-perceptron-with-bi-orthogonally-invariant-disorder-September-24-2026), 24 September 2026, with formulas (2.3), (2.12) and (2.13) there.

- First paper: "without symmetry, concavity, or a smallness restriction."
- First paper, on hard constraints: "A hard-constraint limit would require additional control of the order of limits."
- The second paper writes the potential as `b f` with an inverse temperature `b > 0`; this is the same family.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/222.md)): the formula for spherical weights, and for Ising weights only that the infimum is finite, for continuous potentials, not the convergence. The scope page does not name the third paper. We did not run it.

**What we checked.** The statements, in the three papers themselves (PDFs at commit `d8a83e9` of openai/math, read on
2026-12-16). The proofs were not read here.
