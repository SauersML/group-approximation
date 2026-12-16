---
rg: 2
id: cycle-clique-ramsey-numbers
kind: claim
title: "The Ramsey number of a cycle of length m and a clique of size n is (m - 1)(n - 1) + 1 if m >= n >= 3, except for two triangles (OpenAI)"
---
**ESTABLISHED (literature import)** by `cycle-clique-ramsey-numbers-via-openai`. The theorem is due to
OpenAI, [*Cycle--clique Ramsey numbers*](https://github.com/openai/math/tree/main/preprints/Cycle-clique-Ramsey-numbers-September-25-2026), 25 September 2026.

**In plain words.** Draw all lines between `N` points and colour each red or blue. How large must `N` be so that there is always a red round trip that visits exactly `m` different points, each of them once, or `n` points with only blue lines between them? If `m` is at least `n`, the simplest colouring that avoids both, described below, is the best one, except for `m = n = 3`.

**Statement.** Let `R(C_m, K_n)` be the smallest `N` such that every colouring of the edges of the complete graph on `N` vertices with red and blue contains a red cycle of length exactly `m` or a blue complete graph on `n` vertices. Then `R(C_m, K_n) = (m - 1)(n - 1) + 1` for all integers `m >= n >= 3` except `m = n = 3`, where `R(C_3, K_3) = 6`.

The lower bound is easy: take `n - 1` disjoint red cliques on `m - 1` vertices each, and colour all other edges blue.

**History, as told in the paper.** This is a conjecture of Erdos, Faudree, Rousseau and Schelp. Bondy and Erdos had it for `m >= n^2 - 2`, Nikiforov for `m >= 4n + 2`, and Keevash, Long and Skokan for all `m >= C log n/log log n` with some constant `C`. This contains all pairs with `m >= n` up to finitely many; the new theorem completes this range. For `n = 3, ..., 7` it was known in full (Chartrand and Schuster; Yang, Huang and Zhang; Bollobas and coauthors; Schiermeyer; Chen, Cheng and Zhang), and for `n = 8` also for `8 <= m <= 15`.

**What it gives us.** No page here depends on it yet.

**Not said.** Pairs with `m < n` are not treated. For many of them the same formula is known, by the theorem of Keevash, Long and Skokan above; it is not claimed for all.
