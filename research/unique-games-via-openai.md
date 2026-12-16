---
rg: 2
id: unique-games-via-openai
kind: route
title: "OpenAI: a polynomial-time reduction from 3SAT to unique games with completeness near 1 and soundness near 0"
target: unique-games-conjecture
requires: []
---

**By citation.** OpenAI, [*The Unique Games Theorem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** For all fixed `ε, δ` in `(0, 1/2)` there are an integer `s >= 1` and a deterministic polynomial-time reduction from 3SAT to unweighted unique games with the alphabet `F_2^s` on simple bipartite graphs, in which every constraint is a translation `a(v) = a(u) + c`,
such that a satisfiable formula gives a game of value at least `1 - ε` and an unsatisfiable formula gives a game of value at most `δ`. The alphabet, the degree of the polynomial and its constants depend only on `ε` and `δ`. With `δ = ε` this is the target.

**What older reductions give with it.** Section 8 of the paper lists consequences and credits them to the authors of the reductions: the thresholds for Max-Cut (Khot, Kindler, Mossel and O'Donnell) and vertex cover (Khot and Regev), the theorem of Raghavendra on constraint satisfaction problems, ordering problems, and hardness within every constant factor for weighted multicut,
sparsest cut with selected pairs (there for the task of finding a cut, under Cook reductions), deletion of 2-variable equations, and correlation clustering. For Max-Cut and vertex cover OpenAI also has proofs that do not use this theorem: `max-cut-is-np-hard-above-goemans-williamson`, `vertex-cover-is-np-hard-below-factor-two`.

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/102.md), statement file `UniqueGamesTheorem.lean`). We did not run it.

**How far this was read.** The statement of the theorem, in the paper itself. The proof was not read here.
