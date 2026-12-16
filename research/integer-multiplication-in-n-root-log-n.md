---
rg: 2
id: integer-multiplication-in-n-root-log-n
kind: claim
title: "A deterministic multitape Turing machine multiplies two n-bit integers in time n (1 + log n)^(1/2 + o(1)); conditional on the variable-count Weak Exponential Time Hypothesis for 3-SAT, some pairs need c n (log n)^(1/2) steps (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The logarithmic exponent of integer multiplication on tapes*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf), 24 November 2026, Theorems 1.1 and 1.2.

**Statement.** 1. There is a deterministic Turing machine with a fixed finite number of one-dimensional tapes that computes the exact product of any two `n`-bit integers in worst-case time at most `n (1 + log n)^{1/2 + o(1)}` and visits `O(n)` cells.
2. Conditional. Assume the variable-count Weak Exponential Time Hypothesis for 3-SAT: for no fixed `δ` in `(0, 1)` a deterministic algorithm decides 3-SAT with `v` variables in time `2^{O(v^{1-δ})}` times a polynomial in the input length. Then for every such machine that multiplies exactly there are `c > 0` and `n_0` such that for each `n >= n_0` some pair of `n`-bit integers needs at least `c n (log n)^{1/2}` steps.

**The earlier paper.** OpenAI, [*Integer multiplication below n log n*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf), 23 September 2026, Theorem 1, has the bound `O(n (log n)^{1-κ})` with `κ = 2^{-182}`.

**What it gives us.** No page of ours uses the theorem yet.
