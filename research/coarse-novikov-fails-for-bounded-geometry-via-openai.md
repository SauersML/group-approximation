---
rg: 2
id: coarse-novikov-fails-for-bounded-geometry-via-openai
kind: route
title: "OpenAI: discs with congruence fibres carry a coarse class of infinite order whose index vanishes"
target: coarse-novikov-fails-for-bounded-geometry
requires: []
---

**By citation.** OpenAI, [*A counterexample to the coarse Novikov conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-the-coarse-Novikov-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There is a uniformly discrete bounded-geometry metric space `X`, which is a coarse disjoint union of finite connected graphs of uniformly bounded degree, and an infinite-order element `α ∈ KX_1(X)` such that `μ_X(α) = 0` in `K_1(C*(X))`. Consequently, ordinary coarse assembly for `X` fails to be injective both integrally and after tensoring its domain and target with `Q`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/307.md), statement file `CoarseAssembly.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
