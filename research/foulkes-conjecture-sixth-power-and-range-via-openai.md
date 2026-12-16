---
rg: 2
id: foulkes-conjecture-sixth-power-and-range-via-openai
kind: route
title: "OpenAI: Foulkes' conjecture for sixth powers and a quadratic range for the canonical map"
target: foulkes-conjecture-sixth-power-and-stable-range
requires: []
---
**By citation.** OpenAI, [*Foulkes' conjecture for the sixth symmetric power*](https://github.com/openai/math/tree/main/preprints/Foulkes-Conjecture-for-the-Sixth-Symmetric-Power-September-25-2026), 25 September 2026, Theorem 1.1, for part 1, and
OpenAI, [*Quadratic stabilization of the canonical Foulkes--Howe map*](https://github.com/openai/math/tree/main/preprints/Quadratic-Stabilization-of-the-Canonical-Foulkes-Howe-Map-September-25-2026), 25 September 2026, Theorem 1 and Corollary 4, for part 2.

- Part 1: "For every integer b >= 6 and every finite-dimensional complex vector space V, there is a GL(V)-equivariant injection".
- Part 2: "For every integer a >= 2, every integer b >= a(a - 1), and every finite-dimensional complex vector space V, the map" is surjective.
- The programs for the computer calculation in part 1 are printed in the appendices of the paper. We did not run them.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/210.md)): part 2, and part 1 only for `b >= 30`. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
