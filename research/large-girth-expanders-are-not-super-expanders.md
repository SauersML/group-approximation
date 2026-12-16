---
rg: 2
id: large-girth-expanders-are-not-super-expanders
kind: claim
title: "Reported: one separable uniformly convex Banach space contains coarsely all sequences of bounded degree graphs with girth tending to infinity, so no expander of this kind is a super-expander (Hamad)"
---
**Source.** Contributed by Samir Hamad: *Coarse embeddings of graphs of large girth into a superreflexive Banach space*, <https://hexagonmath.org/abs/2612.02179v2>, version 2 of 15 December 2026, Theorem 1.1.

**Status.** Reported, not refereed; the abstract says "we propose a proof". Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts".

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

For a finite connected graph `G = (V, E)` and a Banach space `Y` let `γ_Y(G)` be the least `γ` such that the average of `‖f(u) - f(v)‖^2` over all pairs `(u, v)` in `V × V` is at most `γ` times the average of `‖f(u) - f(v)‖^2` over the edges, for every `f : V → Y`. A sequence of `d`-regular graphs with `d` fixed and sizes tending to infinity is an *expander* if `γ_Y` is bounded along it for `Y` the real line, and a *super-expander* if it is bounded for every superreflexive `Y`.

**Theorem 1.1 (reported).** There is a separable uniformly convex Banach space `X` such that

1. every sequence of finite connected graphs of uniformly bounded degree and girth tending to infinity has a coarse embedding into `X`, and so has its coarse disjoint union;
2. for every `d ≥ 3` there is `c > 0` such that `γ_X(G) ≥ c (log min(g(G), |V|))^(1/5)` for every finite connected graph `G` of maximal degree at most `d` and girth `g(G)`.

**Consequence.** If the theorem holds, no expander with girth tending to infinity is a super-expander: a uniformly convex space is superreflexive, and by part 2 `γ_X` is unbounded.

## What it answers, by the source

- M. Mendel and A. Naor asked whether every expander is a super-expander, and whether some graphs of bounded degree and logarithmic girth have no coarse embedding into any superreflexive space. If the theorem holds, both answers are no; expanders of logarithmic girth were constructed by A. Lubotzky, R. Phillips and P. Sarnak.
- The expanders of logarithmic girth on `SL_m(F_p)` of G. Arzhantseva and A. Biswas would not be super-expanders. For `m ≥ 3` I. Oppenheim proved that the Cayley graphs of the same groups are super-expanders if the generators come from a fixed finite generating set of `SL_m(Z)`, reduced modulo `p`. So whether such a sequence is a super-expander would depend on the generators.
