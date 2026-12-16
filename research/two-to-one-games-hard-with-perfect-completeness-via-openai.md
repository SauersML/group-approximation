---
rg: 2
id: two-to-one-games-hard-with-perfect-completeness-via-openai
kind: route
title: "OpenAI: the 2-to-1 Games Conjecture with perfect completeness"
target: two-to-one-games-hard-with-perfect-completeness
requires: []
---

**By citation.** OpenAI, [*Perfect completeness for 2-to-1 games*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Perfect-completeness-for-2-to-1-games-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every fixed rational `δ ∈ (0, 1)` there are an integer `q = q(δ) ≥ 2` and a deterministic polynomial-time reduction from 3-SAT to 2-to-1 games with alphabets `[2q]` and `[q]` such that: (i) a satisfiable formula produces a game of value 1; (ii) an unsatisfiable formula produces a game of value at most `δ`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this reduction ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/105.md), statement file `PerfectCompleteness.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
