---
rg: 2
id: heilbronn-triangles-can-be-larger-by-a-power
kind: claim
title: "One can place n points in the unit square such that every triangle has area at least a constant times n^(-2+c), for a fixed c > 0 (OpenAI)"
---
**ESTABLISHED (literature import)** by `heilbronn-triangles-can-be-larger-by-a-power-via-openai`. The theorem is due to
OpenAI, [*A power improvement in the Heilbronn triangle lower bound*](https://github.com/openai/math/tree/main/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026), 25 September 2026.

**In plain words.** Place `n` points in a square such that no three of them form a triangle of very small area. How large can the smallest triangle be? It was thought to be about `1/n^2`, perhaps with a small correction. But one can do better by a fixed power of `n`, though a very small one.

**Statement.** For a set of `n` points in the unit square consider the smallest area of a triangle with corners in the set (zero if three points are on a line). Let `H(n)` be the largest value of this over all sets of `n` points. There are constants `c, a > 0` such that `H(n) >= a n^(-2 + c)` for all large `n`.

**History, as told in the paper.** Heilbronn's conjecture was `H(n) <= C/n^2`. A construction of Erdos gives `H(n) >= a/n^2`. Komlos, Pintz and Szemeredi refuted the conjecture with `H(n) >= a (log n)/n^2`. The weaker conjecture that `H(n) <= C n^(-2 + e)` for every `e > 0`, discussed in a survey of Zakharov, is refuted by the new theorem. The best upper bound is `n^(-7/6 + e)`, by Cohen, Pohoata and Zakharov, after Roth, Schmidt and Komlos, Pintz and Szemeredi. The paper
says that earlier preprints of Ellmann and of Agama claim larger lower bounds, and that there are unresolved issues in the versions that it cites (version 12 of November 2025 and version 13 of May 2026). It adds that its objections concern the arguments in these versions and do not show that such bounds are impossible. We have not opened these preprints.

**What it gives us.** No page here depends on it yet.

**Not said.** The exponent `c` that the paper gives is extremely small, less than `10^(-235)` (our arithmetic from its formulas (3.1) and (8.7)); the paper did not try to make it large. The true order of `H(n)` between the two bounds is not determined.
