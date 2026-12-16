---
rg: 2
id: ramanujan-graphs-in-every-degree-and-even-size
kind: claim
title: "For each degree d at least 3 and each large even n a deterministic algorithm builds a non-bipartite d-regular Ramanujan graph on n vertices, in polynomial time (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Deterministic nonbipartite Ramanujan graphs in every fixed degree*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Deterministic-nonbipartite-Ramanujan-graphs-in-every-fixed-degree-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For every `d >= 3` there is a deterministic algorithm that, for every sufficiently large even `n`, writes down a simple `d`-regular graph on `n` vertices, in a number of steps polynomial in `n` (the exponent may depend on `d`), such
that every eigenvalue `λ` of the adjacency matrix on the functions of sum zero satisfies `|λ| < 2 sqrt(d-1)`. The graph is connected and not bipartite.

**The question it answers.** To construct, in polynomial time and without random choices, non-bipartite Ramanujan graphs of every fixed degree on a prescribed number of vertices. That they exist was known: by Huang, McKenzie and Yau (2024) a random `d`-regular
graph on `n` vertices has the property with a probability that tends to about 0.69, for every `d >= 3` with `dn` even. Explicit ones were known for degrees `q + 1` with `q` a prime power (Lubotzky, Phillips and Sarnak; Margulis;
Morgenstern), and bipartite ones exist in all degrees (Marcus, Spielman and Srivastava; for their multigraphs Cohen gave a deterministic construction).

**What it gives us.** Finite graphs that are as good as the tree allows, in every degree at least three and every large even size, written down by an algorithm. They are not built as Cayley graphs and come without a group, so they do not answer which groups
have Ramanujan Cayley graphs.

**What it leaves open.** An odd number of vertices, when the degree is even.
