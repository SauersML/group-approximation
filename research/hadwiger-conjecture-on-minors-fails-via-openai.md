---
rg: 2
id: hadwiger-conjecture-on-minors-fails-via-openai
kind: route
title: "OpenAI: dense graphs of independence number two without large complete minors"
target: hadwiger-conjecture-on-minors-fails
requires: []
---

**By citation.** OpenAI, [*A counterexample to Hadwiger's conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Corollary 1.2: "There are finite nonempty simple graphs `G` of arbitrarily large order `m` for which `h(G) < 26m/75 + 2/3 < m/2 ≤ χ_f(G) ≤ χ(G)`. Thus Hadwiger's conjecture and its fractional-coloring weakening `χ_f(G) ≤ h(G)` are false." Theorem 1.1 gives independence number at most two.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the statement for the ordinary chromatic number ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/157.md), statement file `HadwigerCounterexample.lean`). We did not run it. The fractional form is outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
