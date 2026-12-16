---
rg: 2
id: graphs-without-k7-minus-minor-are-six-colourable
kind: claim
title: "Every finite graph without the complete graph on seven vertices minus one edge as a minor is six-colourable (Kawarabayashi and Simon; Erginsoy)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Ken-ichi Kawarabayashi and Alexandre Simon, [*Every graph with no K_7^- minor is 6-colorable*](https://arxiv.org/abs/2612.03262), arXiv 2612.03262v1, 2 December 2026, Theorems 1 and 2; Cavit Erginsoy, [*Every graph with no K_7^- minor is six-colourable*](https://arxiv.org/abs/2612.04223), arXiv 2612.04223v2, 3 December 2026, Theorems 1.1 and 1.2.

**Statement.** Let `H` be the complete graph on seven vertices with one edge deleted.
1. Every finite graph without `H` as a minor is six-colourable.
2. A simple 5-connected graph with `n` vertices and at least `4n - 8` edges has `H` as a minor or is the complete multipartite graph with four classes of two vertices.

**The question it answers.** The two papers are independent; by the second its author had a preprint of part 1 on 21 September 2026. Part 1 is a conjecture of Norin and Totschnig, who had it with two adjacent edges deleted; with two disjoint edges deleted it is due to Dvořák, Norin and Rahman. For the complete graph on seven vertices itself, which is the conjecture of Hadwiger for seven, the question is open by both papers.

**What it gives us.** For large complete graphs the conjecture of Hadwiger is false: `hadwiger-conjecture-on-minors-fails`.
