---
rg: 2
id: measurable-conductivity-boundary-nonuniqueness-via-openai
kind: route
title: "OpenAI: nonuniqueness for bounded measurable scalar conductivities in three dimensions"
target: measurable-conductivity-boundary-nonuniqueness
requires: []
---

**By citation.** OpenAI, [*Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: there are real scalar functions `γ_0, γ_1` in `L^∞(B(0, 3))` and constants `0 < c < C < ∞` with "(i) `c ≤ γ_j ≤ C` almost everywhere, for `j = 0, 1`; (ii) both conductivities equal 1 in a neighborhood of the boundary; (iii) `|{x : γ_0(x) ≠ γ_1(x)}| > 0`; (iv) `Λ_{γ_0} = Λ_{γ_1}` as bounded operators from `H^{1/2}(∂B(0, 3))` to `H^{−1/2}(∂B(0, 3))`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/365.md), statement file `Conductivity.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The statement of Corollary 1.2 was read too.
