---
rg: 2
id: seymour-second-neighborhood-conjecture-holds
kind: claim
title: Every nonempty finite oriented graph has a vertex with at least as many second out-neighbours as first ones (OpenAI)
---

**ESTABLISHED (literature import)** by `seymour-second-neighborhood-conjecture-holds-citation`. The result is OpenAI's, not ours.

An *oriented graph* is a finite directed graph without loops, without multiple arcs and without pairs of opposite arcs. For a vertex `v` let `N_1(v)`
be the set of vertices `u` with an arc `v -> u`, and `N_2(v)` the set of vertices at directed distance exactly two from `v`.

**Theorem.** Every nonempty finite oriented graph has a vertex `v` with `|N_1(v)| <= |N_2(v)|`.

**What it gives us.**

*For Cayley graphs of groups the theorem says nothing new, and there it holds for infinite groups too* (short proof here). Let `S` be a finite subset of a group with
`1` not in `S` and no `s` in `S` with `s^-1` in `S`. In the graph with arcs `g -> gs` the claim is that `SS` has at least `|S|` elements outside `S` and `1`. Write
`A` for the union of `S` and `{1}`. If `1 = ab` with `a, b` in `A`, then `a = b = 1`. So `1` is a product of two elements of `A` in only one way, and a theorem of Kemperman
(stated as Theorem 2.2 in Eliahou--Lecouvey, [arXiv:0802.3523](https://arxiv.org/abs/0802.3523)) gives `|AA| >= 2|A| - 1 = 2|S| + 1`. Since `AA` is the union of `1`, `S` and
`SS`, the claim follows. 
The same argument covers every finite vertex-transitive oriented graph. Let `G` be its automorphism group, `H` the stabilizer of a vertex `v`, and `S` the set of all
`g` in `G` with an arc `v -> gv`. Since there are no loops and no opposite arcs, `1` is not in `S`, no `s` in `S` has its inverse in `S`, and `SS` does not meet `H`. So `SS` has at least `|S|`
elements outside `S`. Both sets are unions of cosets `gH`, and dividing by `|H|` gives `|N_2(v)| >= |N_1(v)|`. Hamidoune
([arXiv:math/0603504](https://arxiv.org/abs/math/0603504), Theorem 4) has this for graphs without directed triangles, with bounds for larger distances too. The content of
the new theorem lies in the graphs that are not vertex-transitive.

**What it does not say.** The theorem gives one vertex and not many. Infinite graphs are not covered.

Source: OpenAI, *A proof of Seymour's second-neighborhood conjecture*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026
