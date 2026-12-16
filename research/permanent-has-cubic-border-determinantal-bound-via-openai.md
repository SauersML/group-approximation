---
rg: 2
id: permanent-has-cubic-border-determinantal-bound-via-openai
kind: route
title: "OpenAI: the border determinantal complexity of the m x m permanent is at least c m^3"
target: permanent-has-cubic-border-determinantal-bound
requires: []
---

**By citation.** OpenAI, [*A cubic lower bound for border determinantal complexity of the permanent*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-cubic-lower-bound-for-border-determinantal-complexity-of-the-permanent-September-24-2026/A-cubic-lower-bound-for-border-determinantal-complexity-of-the-permanent-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There exist absolute constants `c > 0` and `m_0` such that, for every integer `m ≥ m_0`", the border determinantal complexity of `per_m` is at least `c m^3`. "One may take `c = 1/(5 529 600e)` and `m_0 = 1408`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the bound, for exact representations and for limits, ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/108.md), statement file `PermanentCubic.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
