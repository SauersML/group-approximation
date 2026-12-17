---
rg: 2
id: gem-fixed-price-from-the-same-key
kind: route
title: Finitely many keys, infinitely many guests, so two neighbours get the same key
target: gem-fixed-price-in-every-compact-group
requires: [gem-two-guests-get-the-same-key]
---
Take `F`, `R`, `c`, `C`, the graph and the words `w_v` from `gem-two-guests-get-the-same-key`. Let `s: F -> K` be a homomorphism to a compact group.

*If `K` is finite.* Colour the vertex `v` with the element `s(w_v)`. These are finitely many colours, so there is an edge `uv` with `s(w_u) = s(w_v)`. In `F` the element `c` is a product of at most `C` conjugates of elements of `R`, of `w_u^-1 w_v`, and of inverses. Apply `s`. The factors that come from `w_u^-1 w_v` become `1`. So `s(c)` is a product of at most `C` conjugates of elements `s(r)^(+-1)`.

*If `K` is a compact Lie group.* It has a continuous bi-invariant distance `d`. For each `m` cover `K` by finitely many sets of diameter less than `1/m` and colour `v` with the first set that contains `s(w_v)`. So there is an edge `uv` with `d(s(w_u), s(w_v)) < 1/m`. Then `s(c)` is a product of at most `C` factors, each of them a conjugate of some `s(r)^(+-1)` or an element at distance less than `1/m` from `1`. There are finitely many patterns: how many factors, which of them are of the first kind, and which `r` and sign belong to them. So one pattern occurs for infinitely many `m`. Along a subsequence the conjugating elements converge, since `K` is compact, and the factors of the second kind tend to `1`. In the limit `s(c)` is a product of at most `C` conjugates of elements `s(r)^(+-1)`.

*If `K` is any compact group.* Let `P` be the set of products of at most `C` conjugates of elements `s(r)^(+-1)`. It is compact. By the theorem of Peter and Weyl, `K` has arbitrarily small closed normal subgroups `N` such that `K/N` is a Lie group. By the last case `s(c)` lies in `PN` for each of them. As `P` is closed, `s(c)` lies in `P`.

This is `gem-fixed-price-in-every-compact-group` with the same `F` and `R`, with `w = c` and `k = C`.
