---
rg: 2
id: log-brunn-minkowski-holds-for-symmetric-bodies-via-openai
kind: route
title: "OpenAI: the even logarithmic Brunn--Minkowski inequality"
target: log-brunn-minkowski-holds-for-symmetric-bodies
requires: []
---

**By citation.** OpenAI, [*The logarithmic Brunn–Minkowski conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "Let `n ≥ 1` and let `K, L ⊂ R^n` be convex bodies satisfying `K = −K` and `L = −L`. For every `0 ≤ λ ≤ 1`, `|W[h_K^{1−λ} h_L^λ]| ≥ |K|^{1−λ} |L|^λ`." Here `W[f]` is the set of all `x` with `<x, u> ≤ f(u)` for all unit vectors `u`.

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/091.md), statement file `LogBrunnMinkowski.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
