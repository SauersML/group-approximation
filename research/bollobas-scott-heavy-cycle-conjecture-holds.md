---
rg: 2
id: bollobas-scott-heavy-cycle-conjecture-holds
kind: claim
title: "Every Eulerian digraph on n vertices with at least one edge and with nonnegative edge weights of total weight W has a directed cycle of weight at least cW/(n-1), for an absolute constant c > 0 (Bai and Wu)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Hanzhi Bai and Xiaohan Wu, [*A proof of the Bollobás-Scott conjecture on heavy cycles*](https://arxiv.org/abs/2612.21974), arXiv 2612.21974v1, 14 December 2026, Theorem 1.4.

**Statement.** There is an absolute constant `c > 0` with the following property. Let `D` be a finite digraph and `f` a nonnegative function on its edges, not zero everywhere, such that at every vertex the sum of `f` over the incoming edges equals that over the outgoing edges. For every nonnegative weight `w` on the edges there is a directed cycle `C`, with `f > 0` on all its edges, whose weight is at least `c Σ_e f(e) w(e) / Σ_v m(v)`, where `m(v)` is the largest value of `f` on an edge at `v`. With `f = 1` this is a cycle of weight at least `c W/n` in every digraph with an edge and equal in- and outdegrees at every vertex.

**The question it answers.** Bollobás and Scott conjectured the case `f = 1` in 1996, with `n - 1` in place of `n`, which is the same up to the constant. It was known up to a logarithmic factor, by Knierim, Larcher, Martinsson and Noever. If the weights of the outgoing edges sum to 1 at each vertex, then `W = n` and some cycle has weight at least `c`; this answers their question. For digraphs without the condition on degrees that is false, by an example of Spencer.

**What it gives us.** No page here uses it yet.
