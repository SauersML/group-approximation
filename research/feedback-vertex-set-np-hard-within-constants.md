---
rg: 2
id: feedback-vertex-set-np-hard-within-constants
kind: claim
title: "For every fixed A >= 1 it is NP-hard to approximate within the factor A the least number of vertices that meet every directed cycle of a digraph (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Constant-factor hardness of directed feedback vertex set*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Constant-factor-hardness-of-directed-feedback-vertex-set-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1, Remark 8.2 and Corollary 8.3.

**Statement.** For a finite digraph `G` without loops let `f(G)` be the least number of vertices whose removal leaves no directed cycle. For every fixed real `A >= 1` there is a deterministic polynomial-time reduction from an NP-hard promise problem to pairs of an unweighted digraph `G` and an integer `k >= 1` with `f(G) <= k` in the first case and `f(G) > A k` in the second. So
approximating `f(G)` within any fixed factor is NP-hard. The same holds for digraphs in which no two vertices are joined in both directions (Remark 8.2), and for the least number of arcs whose removal leaves no directed cycle, on simple digraphs without loops (Corollary 8.3).

**The question it answers.** Whether some constant factor can be reached in polynomial time. The best general algorithms have the factor `O(log n log log n)` (Seymour; Even, Naor, Schieber and Sudan). NP-hardness was known for factors below `√2`, transferred from vertex cover, and for every constant under the Unique Games Conjecture (Guruswami, Manokaran and Raghavendra; Svensson; Guruswami and Lee). The proof here does not use the Unique Games Theorem (`unique-games-conjecture`): it starts from the published theorem on 2-to-1 games with imperfect completeness.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** How the best factor grows with the number of vertices: the paper says that it does not determine this.
