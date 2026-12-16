---
rg: 2
id: planar-anderson-model-is-pure-point-via-openai
kind: route
title: "OpenAI: pure point spectrum for the two-dimensional Anderson model at every positive disorder"
target: planar-anderson-model-is-pure-point
requires: []
---

**By citation.** OpenAI, [*Pure-Point Spectrum for the Two-Dimensional Anderson Model at Every Positive Disorder*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Pure-Point-Spectrum-for-the-Two-Dimensional-Anderson-Model-at-Every-Positive-Disorder-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For each fixed `h > 0`, almost surely `H_v` has pure-point spectral type, admits a complete orthonormal eigenbasis, and has spectrum `σ(H_v) = [−4 − h, 4 + h]`. Its eigenvalues are dense in this interval."

**Lean.** OpenAI's list has a formal proof about this model ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/261.md), statement file `PlanarAndersonSpectrum.lean`), but only of the statement that the spectrum is the interval `[-4 - h, 4 + h]`. The scope page itself says that pure point spectrum is not asserted there. We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
