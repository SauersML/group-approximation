---
rg: 2
id: list-chromatic-number-linear-in-clique-minor-via-openai
kind: route
title: "OpenAI: the Linear List Hadwiger conjecture"
target: list-chromatic-number-linear-in-clique-minor
requires: []
---

**By citation.** OpenAI, [*A linear list-coloring bound in terms of the Hadwiger number*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-linear-list-coloring-bound-in-terms-of-the-Hadwiger-number-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "There is an absolute integer `C ≥ 1` such that every finite nonempty simple graph `G` satisfies `ℓ(G) ≤ Ch(G)`." Here `ℓ(G)` is the list chromatic number.

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/157.md), statement file `ListHadwiger.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
