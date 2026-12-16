---
rg: 2
id: auslander-reiten-conjecture-fails-via-openai
kind: route
title: "OpenAI: an algebra with eight simple modules against the conjecture of Auslander and Reiten"
target: auslander-reiten-conjecture-fails
requires: []
---

**By citation.** OpenAI, [*An explicit counterexample to the Auslander-Reiten conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-explicit-counterexample-to-the-Auslander-Reiten-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `k = F_2(q, H_1, H_2)`, where `q, H_1, H_2` are algebraically independent. There exist a finite-dimensional `k`-algebra `Λ` and a finite-dimensional nonprojective left `Λ`-module `Z` such that `Ext^i_Λ(Z, Z) = 0 = Ext^i_Λ(Z, Λ)` for every integer `i ≥ 1`. The module `Z` is Gorenstein-projective. The semisimple quotient is `Λ/rad Λ ≃ k^8`, so the algebra is split with eight isomorphism classes of simple modules; also `rad(Λ)^4 ≠ 0`. These conclusions persist after every field extension of `k`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/199.md), statement file `AuslanderReiten.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
