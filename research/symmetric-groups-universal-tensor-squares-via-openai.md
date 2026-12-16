---
rg: 2
id: symmetric-groups-universal-tensor-squares-via-openai
kind: route
title: "OpenAI: universal tensor squares for symmetric groups, and the staircase partition"
target: symmetric-groups-have-universal-tensor-squares
requires: []
---
**By citation.** OpenAI, [*Universal Tensor Squares for Symmetric Groups*](https://github.com/openai/math/tree/main/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026), 24 September 2026, Theorem 1.1, for part 1, and
OpenAI, [*A Cyclic Polytabloid Proof of Saxl's Conjecture*](https://github.com/openai/math/tree/main/preprints/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026), 24 September 2026, Theorem 1.1, for part 2.

- Part 1: "For every positive integer n not in {2, 4, 9} there is a partition lambda of n such that g(lambda, lambda, nu) > 0 for
  every partition nu of n." Here `g` is the Kronecker coefficient, the multiplicity in the tensor product.
- Part 2: "For every integer m >= 1 and every partition lambda of N_m, g(rho_m, rho_m, lambda) > 0", with `rho_m` the staircase.

The first paper uses a stronger form of the second one.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/205.md)): both parts. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
