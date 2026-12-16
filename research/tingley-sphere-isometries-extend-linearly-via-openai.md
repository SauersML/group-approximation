---
rg: 2
id: tingley-sphere-isometries-extend-linearly-via-openai
kind: route
title: "OpenAI: the radial extension of a surjective isometry between unit spheres is linear"
target: tingley-sphere-isometries-extend-linearly
requires: []
---

**By citation.** OpenAI, [*A positive solution to Tingley's problem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-positive-solution-to-Tingleys-problem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `X, Y` be nonzero real Banach spaces and let `f : S_X → S_Y` be a surjective isometry. Then `T(0) = 0`, `T(x) = ‖x‖ f(x/‖x‖)` (`x ≠ 0`) is a surjective real-linear isometry. It is the unique linear extension of `f`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/322.md), statement file `TingleySphereIsometry.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
