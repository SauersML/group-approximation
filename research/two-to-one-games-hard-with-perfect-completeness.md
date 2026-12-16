---
rg: 2
id: two-to-one-games-hard-with-perfect-completeness
kind: claim
title: "For every rational delta in (0, 1) it is NP-hard to tell satisfiable 2-to-1 games from 2-to-1 games of value at most delta, with alphabets that depend only on delta (OpenAI)"
distinct_from:
  two-to-two-games-theorem: "that has completeness 1 - eps and linear 2-to-2 constraints; here the good instances are satisfiable and the constraints are 2-to-1 maps."
  rich-2to1-perfect-completeness-conjecture: "that asks in addition that the pairings at each left vertex are uniformly distributed; the theorem here has no such condition."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Perfect completeness for 2-to-1 games*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Perfect-completeness-for-2-to-1-games-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** A 2-to-1 game is a finite bipartite multigraph with left alphabet `{1, ..., 2q}`, right alphabet `{1, ..., q}` and for each edge a map between them under which each right letter has exactly two preimages. Its value is the largest share of edges that a labelling of the vertices can satisfy. For every fixed rational `δ` in `(0, 1)` there are a `q` and a
deterministic polynomial-time reduction from 3-SAT to 2-to-1 games with these alphabets such that a satisfiable formula gives a game of value 1 and an unsatisfiable formula gives a game of value at most `δ`.

**The question it answers.** The 2-to-1 Games Conjecture of Khot with perfect completeness. With completeness `1 - ε` it was a theorem of Khot, Minzer and Safra, with earlier parts by Dinur, Khot, Kindler, Minzer and Safra and by Barak, Kothari and Steurer. With perfect completeness Austrin, O'Donnell, Tan and Wright had 2-to-1 games with value at most `23/24 + ε` in the bad case, and Fei, Minzer and Wang had 4-to-1 games with arbitrarily small value.

**What it gives us.** It settles the sentence on perfect completeness in `two-to-two-games-theorem` for 2-to-1 constraints. It does not settle `rich-2to1-perfect-completeness-conjecture`: the paper says that the condition of richness is not part of the theorem.

**What it leaves open.** The same with the condition of richness (Braverman, Khot and Minzer).
