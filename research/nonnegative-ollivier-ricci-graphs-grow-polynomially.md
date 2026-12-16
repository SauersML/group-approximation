---
rg: 2
id: nonnegative-ollivier-ricci-graphs-grow-polynomially
kind: claim
title: "Graphs of bounded degree with nonnegative Ollivier-Ricci curvature have polynomial growth, with a degree that depends only on the maximum degree (Bai, Cheng and Hua)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Shuliang Bai, Haoxuan Cheng and Bobo Hua, [*Bounded-degree graphs with nonnegative Ollivier-Ricci curvature have polynomial volume growth*](https://arxiv.org/abs/2612.08697), arXiv 2612.08697v1, 5 December 2026, Theorem 1.2.

**Statement.** Let `G` be a connected simple graph of maximum degree at most `d ≥ 2` with nonnegative Lin-Lu-Yau curvature; this holds if its Ollivier-Ricci curvature is nonnegative. Then every ball of radius `r ≥ 1` in `G` has at most `C r^b` vertices, where `b = ⌊3d/2⌋ - 2` and `C` depends only on `d`. If `G` is bipartite, one can take `b = ⌊d/2⌋`, and this exponent is optimal.

**The question it answers.** The polynomial growth conjecture of Benson, Ralli and Tetali, a discrete form of the theorem of Bishop and Gromov. For vertex-transitive graphs it was proved by Brena, Hutchcroft and Münch.

**What it gives us.** For a Cayley graph with this curvature condition polynomial growth makes the group virtually nilpotent, by the theorem of Gromov. For Cayley graphs this follows already from the vertex-transitive case.
