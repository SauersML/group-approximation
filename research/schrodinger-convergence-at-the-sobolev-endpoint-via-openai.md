---
rg: 2
id: schrodinger-convergence-at-the-sobolev-endpoint-via-openai
kind: route
title: "OpenAI: endpoint convergence for the Schrodinger equation, in the plane and in higher dimensions"
target: schrodinger-convergence-at-the-sobolev-endpoint
requires: []
---

**By citation.** OpenAI, [*Endpoint convergence for the planar Schrodinger equation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Endpoint-convergence-for-the-planar-Schrodinger-equation-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 of the first paper, in part: "For every `f ∈ H^{1/3}(R^2)` there is a set `E_f ⊂ R^2` of full Lebesgue measure such that, for each `x ∈ E_f`, the finite limit `u_f(x, t) = lim_{a↓0} U_a f(x, t)` exists for every real `0 < t < 1`, and `lim_{t↓0} u_f(x, t) = f^*(x)`." Theorem 1.1 of the second paper is the same for "every fixed integer `n ≥ 3` and every complex-valued `f ∈ H^{s_n}(R^n)`" with `s_n = n/(2(n+1))`.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of both theorems, with their definitions, in the papers themselves. The second paper is linked on the page of the claim. The proofs were not read here.
