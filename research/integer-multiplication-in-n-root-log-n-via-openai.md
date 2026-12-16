---
rg: 2
id: integer-multiplication-in-n-root-log-n-via-openai
kind: route
title: "OpenAI: multitape integer multiplication with logarithmic exponent 1/2 + o(1), and a conditional lower bound"
target: integer-multiplication-in-n-root-log-n
requires: []
---

**By citation.** OpenAI, [*The logarithmic exponent of integer multiplication on tapes*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf), 24 November 2026, Theorems 1.1 and 1.2.

**The theorem in the source.** Theorem 1.1: "There is a deterministic multitape Turing machine that computes the full product of two `n`-bit integers in worst-case time at most `n(1 + log n)^{1/2+o(1)}`, visiting `O(n)` tape cells." Theorem 1.2: "Assume variable-count Weak ETH. For every deterministic multitape machine that multiplies exactly there are constants `c > 0` and `n_0` such that, for each `n ≥ n_0`, some pair of `n`-bit operands requires at least `c n √(log n)` steps."

**The earlier paper.** The earlier paper is OpenAI, [*Integer multiplication below n log n*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the upper bound ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/109.md), statement file `NearSquareRootMultiplication.lean`). We did not run it. The same page names one for the lower bound (`MultitapeWeakETH.lean`).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The same for the earlier paper.
