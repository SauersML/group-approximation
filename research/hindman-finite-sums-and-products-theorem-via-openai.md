---
rg: 2
id: hindman-finite-sums-and-products-theorem-via-openai
kind: route
title: "OpenAI: finite sums and finite products of one set in a single colour"
target: hindman-finite-sums-and-products-theorem
requires: []
---

**By citation.** OpenAI, [*Monochromatic finite sums and products in the positive integers*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `r, m ≥ 1` be integers, and fix real numbers `R ≥ 2` and `D ≥ 1`. For every coloring `χ : N → [r]`, there are distinct positive integers `a_1 < · · · < a_m` and a color `c ∈ [r]` such that `χ(∑_{j∈J} a_j) = χ(∏_{j∈J} a_j) = c` for every `∅ ≠ J ⊆ [m]`." The theorem adds that `a_1 > R` and `a_d > R (∑_{k<d} a_k + ∏_{k<d} a_k)^D` for `2 ≤ d ≤ m` can be had.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
