---
rg: 2
id: affine-four-space-cancellation-fails-over-c-via-openai
kind: route
title: "OpenAI: an explicit hypersurface in five-space whose product with a line is affine five-space"
target: affine-four-space-cancellation-fails-over-c
requires: []
---

**By citation.** OpenAI, [*An explicit failure of complex affine-space cancellation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-explicit-failure-of-complex-affine-space-cancellation-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "The algebra `A` in (1.2) is an integral complex algebra of dimension four. For an independent variable `w`, `A[w] ≃ C^{[5]}`, `A ≄ C^{[4]}`." Here `C^{[n]}` is the polynomial ring in `n` variables. Corollary 1.2: "The polynomial `H` in (1.2) is not a coordinate of `P = C[p, s, u, F, J]`, but it is a coordinate of `P[w]` for one independent variable `w`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/047.md), statement file `ComplexCancellation.lean`). We did not run it. The stable coordinate conjecture is outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
