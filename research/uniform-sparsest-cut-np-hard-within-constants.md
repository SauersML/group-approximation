---
rg: 2
id: uniform-sparsest-cut-np-hard-within-constants
kind: claim
title: "For every fixed C > 1 it is NP-hard to approximate Uniform Sparsest Cut within the factor C (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Constant-factor hardness of uniform sparsest cut*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `G` be a finite undirected graph on `N` vertices whose edges have nonnegative rational capacities. For a set `S` of vertices, not empty and not everything, let `c(S)` be the total capacity between `S` and its complement, and let `Φ(G)` be the least value of `c(S) / (|S| (N - |S|))`. For every fixed real `C > 1` there is a polynomial-time reduction that turns a 3-SAT
formula into such a graph and a rational number `a > 0` with `Φ(G) <= a` if the formula is satisfiable and `Φ(G) > C a` if it is not.

**The question it answers.** Whether Uniform Sparsest Cut has an approximation within a constant factor. The best factor known is `O(√(log N))` (Arora, Rao and Vazirani). Hardness for every constant was known under the Small-Set Expansion hypothesis (Raghavendra, Steurer and Tulsiani), and a polynomial-time approximation scheme was excluded under an assumption on SAT (Ambühl, Mastrolilli and Svensson). The proof here does not use the Unique Games Theorem (`unique-games-conjecture`): it is a direct reduction from 3-SAT. The paper notes that with the Unique Games Theorem an older reduction (Chawla, Krauthgamer, Kumar, Rabani and Sivakumar) gives the hardness of a different form, in which only selected pairs of vertices count.

**What it gives us.** For expansion: let `h(G)` be the least value of `c(S) / |S|` over the nonempty sets `S` of at most `N/2` vertices. For every fixed `C >= 1` it is NP-hard to find a set `S` of this kind with `c(S) / |S| <= C h(G)`. Proof: for such `S` the number `N - |S|` lies between `N/2` and `N`, so `h(G) / N <= Φ(G) <= 2 h(G) / N`, and the set found has
`c(S) / (|S| (N - |S|)) <= 2 C h(G) / N <= 2 C Φ(G)`.

**What it leaves open.** How the best factor grows with `N`, between every constant and `O(√(log N))`. Also, the theorem is about graphs with rational capacities; for graphs without capacities the paper cites only that the exact problem is NP-complete (Bonsma, Broersma, Patel and Pyatkin).
