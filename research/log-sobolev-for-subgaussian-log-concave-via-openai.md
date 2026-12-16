---
rg: 2
id: log-sobolev-for-subgaussian-log-concave-via-openai
kind: route
title: "OpenAI: a dimension-free logarithmic Sobolev inequality for subgaussian log-concave measures"
target: log-sobolev-for-subgaussian-log-concave
requires: []
---

**By citation.** OpenAI, [*A dimension-free logarithmic Sobolev inequality for subgaussian log-concave measures*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-dimension-free-logarithmic-Sobolev-inequality-for-subgaussian-log-concave-measures-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There is an absolute constant `C < ∞` with the following property. For every `n ≥ 1`, every centered log-concave probability measure `μ` with a Lebesgue density on `R^n`, and every `a > 0` satisfying (1.1) for `X ∼ μ`, `Ent_μ(f^2) ≤ C a^2 ∫ |Df|^2 dμ` for every `f ∈ C_c^∞(R^n)`." Condition (1.1) is the bound for linear functions on the page of the claim.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The statement of Corollary 1.2 was read too.
