---
rg: 2
id: noncoordinate-polynomial-affine-zero-fibre-via-openai
kind: route
title: "OpenAI: an explicit counterexample to the Abhyankar-Sathaye conjecture"
target: noncoordinate-polynomial-with-affine-zero-fibre
requires: []
---
**By citation.** OpenAI, [*An explicit noncoordinate polynomial with affine three-space zero fibre*](https://github.com/openai/math/tree/main/preprints/An-explicit-noncoordinate-polynomial-with-affine-three-space-zero-fibre-September-24-2026), 24 September 2026.

- Theorem 1.1, for the polynomial defined in (1.1) and (1.2) there: `R/(F)` is isomorphic to a polynomial ring in three variables, and
  the gradient of `F` is zero at `(2, 0, -1/2, 1/2)`. "Consequently F is not a coordinate of R." This point lies on the fibre `F = -1`.
- Corollary 1.2 has all dimensions `n >= 4`.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/049.md)): the counterexample in every dimension from four on. It also has a polynomial, from a companion paper, that becomes a coordinate after adding one variable but is none before, and a result on commuting derivations. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
