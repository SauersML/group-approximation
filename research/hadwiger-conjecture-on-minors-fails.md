---
rg: 2
id: hadwiger-conjecture-on-minors-fails
kind: claim
title: "Some finite graphs without three independent vertices need more colours than the order of their largest complete minor (OpenAI)"
distinct_from:
  op-hadwiger-covering-conjecture: "that is another conjecture of Hadwiger, on covering a convex body by smaller copies; this one is on colouring graphs."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A counterexample to Hadwiger's conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** There are finite graphs `G` with arbitrarily large number `m` of vertices, any three of which contain an edge, such that the largest complete graph that is a minor of `G` has order less than `26m/75 + 2/3`, while `G` needs at least `m/2`
colours, even in the fractional sense.

**The question it answers.** Hadwiger's conjecture of 1943 that a graph with chromatic number `t` has the complete graph on `t` vertices as a minor. It is true for `t <= 6` (Hadwiger; Wagner with the four colour theorem; Robertson, Seymour and Thomas).

**What it gives us.** Chromatic number `t` does not give a complete minor of order `t`. It does give one of order at least `t/C` for a constant `C`: this is a second theorem of OpenAI,
[*A linear list-coloring bound in terms of the Hadwiger number*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-linear-list-coloring-bound-in-terms-of-the-Hadwiger-number-September-23-2026/paper.pdf), 23 September 2026, for the list chromatic number, which is
at least the chromatic number (`list-chromatic-number-linear-in-clique-minor`). So an argument that turns many colours into a large complete minor stays right after a constant factor is lost. A further paper of OpenAI,
[*A counterexample to the Colin de Verdière chromatic conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026/paper.pdf), gives another family that refutes the conjecture (`colin-de-verdiere-chromatic-conjecture-fails`).
