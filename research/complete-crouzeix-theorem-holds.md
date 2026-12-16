---
rg: 2
id: complete-crouzeix-theorem-holds
kind: claim
title: "A polynomial with matrix coefficients, evaluated at an operator, is at most twice as large as on the numerical range (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The complete Crouzeix theorem: optimal similarity and a common positive boundary representation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-complete-Crouzeix-theorem-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.2 and 1.3 and Corollaries 6.1 and 6.3.

**Statement.** Let `A` be a bounded operator on a complex Hilbert space and let `W(A) = {<x, Ax> : ||x|| = 1}` be its numerical range. For every polynomial `P(z) = sum_j B_j z^j` whose coefficients `B_j` are complex
`m x m` matrices, for every `m` and every degree,
`|| sum_j A^j ⊗ B_j || <= 2 sup{ ||P(z)|| : z in W(A) }`. No smaller constant works for all `A` and `P`.

**The question it answers.** Crouzeix's conjecture of 2004, in its complete form with matrix coefficients. For scalar coefficients (`m = 1`) the paper cites earlier preprints of 2026 with the constant two, by Jin, by Lorist and Schwenninger
([arXiv:2608.03841](https://arxiv.org/abs/2608.03841)) and by Luo.

**What it gives us.** A tool for one element of a group algebra: for `a` in `C*(G)` or `L(G)`, the shape of the numerical range controls all polynomials in `a`, with the constant two, in all matrix sizes at once. We have no page that uses it yet.
