---
rg: 2
id: tachikawa-second-conjecture-fails-via-openai
kind: route
title: "OpenAI: a symmetric algebra with a non-projective module that has no self-extensions"
target: tachikawa-second-conjecture-fails
requires: []
---

**By citation.** OpenAI, [*A counterexample to Tachikawa's second conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Tachikawas-second-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `k = F_2(q, H_1, H_2)`, where `q, H_1, H_2` are algebraically independent. There exist a finite-dimensional associative unital symmetric `k`-algebra `A` and a finite-dimensional unital left `A`-module `M` such that `M` is nonprojective and `Ext^i_A(M, M) = 0` for every integer `i > 0`. In particular, Tachikawa's second conjecture is false."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/199.md), statement file `Tachikawa.lean`). We did not run it. The other conjectures named in the abstract are outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
