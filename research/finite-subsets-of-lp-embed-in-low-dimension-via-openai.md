---
rg: 2
id: finite-subsets-of-lp-embed-in-low-dimension-via-openai
kind: route
title: "OpenAI: dimension reduction in L_p with subpolynomial dimension for every fixed distortion above one"
target: finite-subsets-of-lp-embed-in-low-dimension
requires: []
---

**By citation.** OpenAI, [*Subpolynomial dimension reduction in Lp*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-dimension-reduction-in-Lp-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every `D > 1` there is a constant `C_{p,D} < ∞` such that, for every integer `n ≥ 2`, `log n / log(1 + 2D) ≤ d_p(n, D) ≤ exp(C_{p,D} (log n)^{γ(p)})`. For exact embeddings, `⌊(n−1)/4⌋^2 ≤ d_p(n, 1) ≤ (n choose 2)` (`n ≥ 9`)."

**Lean.** OpenAI's list of formal proofs names a Lean proof of these bounds ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/094.md), statement file `SubpolynomialLp.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
