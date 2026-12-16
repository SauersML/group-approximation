---
rg: 2
id: smooth-map-with-simple-lebesgue-spectrum-via-openai
kind: route
title: "OpenAI: a diffeomorphism of the three-torus whose mean-zero functions are one copy of the regular representation of Z"
target: smooth-map-with-simple-lebesgue-spectrum
requires: []
---

**By citation.** OpenAI, [*A smooth three-torus diffeomorphism with simple Lebesgue spectrum*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-smooth-three-torus-diffeomorphism-with-simple-Lebesgue-spectrum-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 6.1.

**The theorem in the source.** Theorem 1.1: "There exist a `C^∞` volume-preserving diffeomorphism `T : T³ → T³` and a real function `f ∈ L²_0(T³, μ)` such that `{f ∘ T^n : n ∈ Z}` is an orthonormal basis of `L²_0(T³, μ)`. Consequently `T` is ergodic, and `U_T` on this space is unitarily equivalent to multiplication by the coordinate `w` on `L²(S¹, m)`." Corollary 6.1 gives mixing of all orders and zero entropy; for the orders above two it uses the theorem in `mixing-implies-mixing-of-all-orders`.

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/144.md), statement file `ThreeTorus.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
