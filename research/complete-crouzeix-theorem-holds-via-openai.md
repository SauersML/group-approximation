---
rg: 2
id: complete-crouzeix-theorem-holds-via-openai
kind: route
title: "OpenAI: an optimal similarity with condition number at most two and one positive density on the boundary"
target: complete-crouzeix-theorem-holds
requires: []
---

**By citation.** OpenAI, [*The complete Crouzeix theorem: optimal similarity and a common positive boundary representation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-complete-Crouzeix-theorem-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.2 and 1.3 and Corollaries 6.1 and 6.3.

**The theorem in the source.** Corollary 6.1: "For every pair of positive integers `n, m`, every `A ∈ M_n(C)`, every nonnegative integer `d`, and every choice of matrices `B_0, ..., B_d ∈ M_m(C)`, the polynomial `P(z) = Σ B_j z^j` satisfies `‖P[A]‖ = ‖Σ A^j ⊗ B_j‖ ≤ 2 max_{z ∈ W(A)} ‖P(z)‖`. The constant is independent of both matrix sizes and the degree. No smaller constant holds uniformly over these choices." The introduction says that Corollary 6.3 "transfers it to all bounded Hilbert-space operators, including those on nonseparable spaces".

**A second proof** is in OpenAI, [*A direct proof of the complete Crouzeix inequality*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-direct-proof-of-the-complete-Crouzeix-inequality-September-26-2026/paper.pdf), 26 September 2026.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the inequality for all bounded operators and the optimality of the constant ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/325.md), statement file `CrouzeixHilbert.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
