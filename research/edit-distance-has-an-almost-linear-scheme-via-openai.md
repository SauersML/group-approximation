---
rg: 2
id: edit-distance-has-an-almost-linear-scheme-via-openai
kind: route
title: "OpenAI: an almost-linear approximation scheme for edit distance"
target: edit-distance-has-an-almost-linear-scheme
requires: []
---

**By citation.** OpenAI, [*An Almost-Linear Approximation Scheme for Edit Distance*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-Almost-Linear-Approximation-Scheme-for-Edit-Distance-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in part: there is "one uniform randomized algorithm that, given `x, y` and a rational `ε ∈ (0, 1)`, returns a nonnegative integer `D` such that `Pr[ED(x, y) ≤ D ≤ (1 + ε) ED(x, y)] ≥ 2/3`. For every fixed rational `ε`, its worst-case expected running time on strings of total length `N` is `N^{1+o(1)}` as `N → ∞` on the logarithmic-word RAM."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/121.md), statement file `EditApproximation.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
