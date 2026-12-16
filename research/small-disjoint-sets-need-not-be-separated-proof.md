---
rg: 2
id: small-disjoint-sets-need-not-be-separated-proof
kind: route
title: "Transpositions along the edges of a graph without symmetries"
target: small-disjoint-sets-need-not-be-separated
requires: []
---
This is the proof of S. Wan ([arXiv:2608.00504v3](https://arxiv.org/abs/2608.00504v3), Section 3), in our words. The source uses only the first of the two cases at the end. For this graph that is enough: if `g` maps every edge to an edge, then the degree of `g(n)` is at least the degree of `n`, so `g(n) ≥ n` for all `n`, and hence `g = 1`.

**A graph without symmetries.** Let `Γ` be the graph with vertex set `N = {1, 2, 3, ...}` in which `m < n` are joined by an edge if and only if `n ≤ 2m`. The vertex `n` is joined to `n + 1, ..., 2n` and to the numbers `m < n` with `m ≥ n/2`. These are `n` and `⌊n/2⌋` vertices. So `n` has degree `n + ⌊n/2⌋`. This number grows strictly with `n`, so different vertices have different degrees. An automorphism of `Γ` preserves degrees, so it fixes every vertex.

**The two sets.** Let `A` be the set of the transpositions `(i j)` for which `{i, j}` is an edge of `Γ`, and `B` the set of all other transpositions in `S`. They are disjoint and countable.

**The claim.** Let `X` be a subset of `S` with `1 ∈ X = X^-1`, and let `1 ≠ g ∈ X`. We have `g (i j) g^-1 = (g(i) g(j))`. As `g` is not an automorphism of `Γ`, one of the following holds.

- There is an edge `{i, j}` such that `{g(i), g(j)}` is not an edge. Then `g (i j) g^-1` is in `B`.
- There is a pair `{i, j}` that is not an edge such that `{g(i), g(j)}` is an edge. Then `g^-1 (g(i) g(j)) g = (i j)` is in `B`, and `(g(i) g(j))` is in `A`.

Both `g` and `g^-1` are in `X`. So in both cases `XAX` contains an element of `B`. ∎
