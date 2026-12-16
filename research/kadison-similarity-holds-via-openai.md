---
rg: 2
id: kadison-similarity-holds-via-openai
kind: route
title: "OpenAI: commutators with a von Neumann algebra have a uniform bound for all matrix sizes, which gives the similarity"
target: kadison-similarity-holds
requires: []
---

**By citation.** OpenAI, [*Kadison's similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2 and Corollary 1.3.

**The theorem in the source.** Theorem 1.1: "Let `A` be any unital complex C*-algebra, let `H` be any complex Hilbert space, and let `π : A → B(H)` be a bounded, complex-linear, unital algebra homomorphism. There exists an operator `S ∈ B(H)`, invertible with bounded inverse, such that `ρ(a) = S π(a) S^{-1}` (`a ∈ A`) is a `*`-homomorphism." Theorem 1.2 is part 2 of the target and Corollary 1.3 is part 3.

**Lean.** OpenAI's list of formal proofs names a Lean proof of all three parts ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/288.md), statement file `KadisonSimilarity.lean`). We did not run it. The commutator estimate has its own statement file, `UniformCommutator.lean`.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
