---
rg: 2
id: planar-unit-distances-have-a-power-saving-via-openai
kind: route
title: "OpenAI: a power saving over the exponent 4/3 for planar unit distances"
target: planar-unit-distances-have-a-power-saving
requires: []
---

**By citation.** OpenAI, [*A power saving for planar unit distances*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There are absolute constants `0 < C < ∞` and `1 ≤ β < 4/3` such that `u(n) ≤ Cn^β` for every nonnegative integer `n`." Here `u(n)` is the largest number of unit distances among `n` points.

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/167.md), statement file `PlanarUnitDistances.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
