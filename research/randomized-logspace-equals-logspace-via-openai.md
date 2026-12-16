---
rg: 2
id: randomized-logspace-equals-logspace-via-openai
kind: route
title: "OpenAI: exact derandomization of polynomial-time logarithmic-space computation"
target: randomized-logspace-equals-logspace
requires: []
---

**By citation.** OpenAI, [*Exact Derandomization of Logarithmic Space: L = RL = BPL*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-Derandomization-of-Logarithmic-Space-L-equals-RL-equals-BPL-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**The theorem in the source.** Theorem 1.1: "`L = RL = BPL`." Theorem 1.2: "There is a uniform deterministic algorithm which, on input `(x, 1^q)` with `q ≥ 1`, outputs an integer `0 ≤ a ≤ 2^{q+2}` satisfying `|a 2^{-(q+2)} − p_M(x)| ≤ 2^{-q}`. It uses `O(log(n + 2) + q)` work space and `(n + 2)^{O(1)} 2^{O(q)}` time."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the equality of the three classes (Theorem 1.1) ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/103.md), statement file `LogspaceEquality.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
