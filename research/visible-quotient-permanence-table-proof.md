---
rg: 2
id: visible-quotient-permanence-table-proof
kind: route
title: The largest visible quotient is a reflection, and the class is closed under ultraproducts
target: visible-quotient-permanence-table
requires:
  - graph-products-preserve-sofic-and-hyperlinear
  - amenable-quotient-preserves-metric-approximability
  - kun-thom-nonsofic-wreath
---

`C` is the class of countable sofic or countable hyperlinear groups. We use these facts.

* (C1) `C` contains the finite groups and is closed under subgroups and finite direct products.
* (C2) A countable subgroup of an algebraic ultraproduct of groups in `C` is in `C`. A countable group is in `C` if for every `g != 1` it has a homomorphism to a group in `C` that does not kill `g`.
* (C3) `C` is closed under free products and graph products (`graph-products-preserve-sofic-and-hyperlinear`), under extensions with amenable quotient (`amenable-quotient-preserves-metric-approximability`), and so under overgroups of finite index: the normal core is in `C` and has finite quotient.

By (C2), `S(G)` is in `C`. The universal property and functoriality are clear. If `H <= G` then `R(H) <= R(G)`.

**Row 1.** Homomorphisms from `G/M` to groups in `C` are the same as homomorphisms from `G`, since all of these kill `M`.

**Row 2.** The projections give `R(G x G') <= R(G) x R(G')`, the inclusions give the other direction. The same works for restricted sums.

**Row 3.** Let `H` be normal in `G` with amenable quotient. `R(H)` is characteristic in `H`, so it is normal in `G`. `G/R(H)` is an extension of `H/R(H)`, which is in `C`, by an amenable quotient, so it is in `C`. So `R(G) <= R(H)`, and the other inclusion is clear. If `H` has finite index, let `K` be its normal core. Then `R(G) = R(K) <= R(H) <= R(G)`.

**Row 4.** Let `I` be the directed index set. `phi_i(R(G_i)) <= R(G)` by functoriality. Conversely let `g` in `G` be outside all `phi_i(R(G_i))`. Choose `i_0` and `g_0` in `G_(i_0)` with `phi_(i_0)(g_0) = g`, and let `g_i` be the image of `g_0` in `G_i` for
`i >= i_0`. Then `g_i` is not in `R(G_i)`. Let `U` be an ultrafilter on `I` that contains all sets `{i : i >= j}`. Send an element of `G`, represented by `h` in some `G_j`, to the class of the images of `h` in `S(G_i)`, `i >= j`, in the ultraproduct of the `S(G_i)`. This is a well-defined homomorphism, its image is in `C` by (C2), and `g` is not killed. So `g` is not in `R(G)`.
For the version in words: if the image of `w` is `phi_i(r)` with `r` in `R(G_i)`, then `w` and `r` agree in some later `G_m`, so `w` is in `R(G_m)`. The statement on `S(G)` follows, since the colimit of the `G_i/R(G_i)` is `G` modulo the union of the `phi_i(R(G_i))`.

**Row 5.** Suppose that `w` is not in `R(G_n)` for infinitely many `n`. Take a nonprincipal ultrafilter that contains the set of these `n`, and send the generators of `G` to their classes in the ultraproduct of the `S(G_n)`. Every relation of `G` holds in `G_n` for large `n`, so this is a homomorphism from `G`. Its image is in `C`, and `w` is not killed. So `w` is not in `R(G)`.

**Row 6.** The graph product `P` of the `S(G_v)` is in `C` by (C3); for an infinite graph it is a directed union of graph products over finite graphs. A homomorphism from the graph product of the `G_v` to a group in `C` kills each `R(G_v)`, so it factors through `P`. So `P` is the largest quotient in `C`. Free products are the case of a graph without edges.

**Row 7.** A homomorphism from `colim G_i` to a group `T` in `C` is a compatible family of homomorphisms `G_i -> T`. These are the same as compatible families `S(G_i) -> T`. This gives the first formula. For doubles let `T = S(G *_H G)` and let `i_1, i_2 : G -> T` be the two maps. They are injective, because folding the two copies gives a map from `G *_H G` to `G`, which is in `C`.
They agree on `H`, so they agree on `D`, by the definition of the dominion. So `T` is a quotient of `G *_D G`, and it follows that `T = S(G *_D G)`. If `i_1(g) = i_2(g')`, folding gives `g = g'`. Two homomorphisms `f_1, f_2` from `G` to a group in `C` that agree on `H` factor through `T`, so `f_1(g) = f_2(g)`. So `g` is in `D`.

**Row 8.** Let `(n, l)` be in `R(N x| L)`. The projection to `L` shows that `l` is in `R(L)`. For a characteristic subgroup `M` of finite index in `N` consider the homomorphism to the finite group `(N/M) x| Aut(N/M)`. It kills `(n, l)`, so `n` is in `M` and `l` acts trivially on `N/M`. The intersection of these `M` is trivial, because `N` is finitely generated and residually finite. So
`n = 1`, and `l` acts trivially on `N`. The inclusion `R(L) <= R(N x| L)` is clear.

**Row 9.** That `~` is an equivalence relation is clear, and `L` preserves it because `l b_x l^(-1) = b_(lx)`. Let `x ~ y` with `x != y`. In `S(W)` the image of `b_x` is that of `b_y`, which commutes with the image of `b'_x`. So the image of the copy of `B` at `x` is abelian, and by transitivity this holds at every place. So the map from `W` to `S(W)` factors through
`B^ab wr_X L`, and by the definition of `~` through `W' = B^ab wr_(X/~) L`. So `S(W)` is a quotient of `W'` in `C`, and since `W'` is a quotient of `W`, `S(W) = S(W')`.

**Row 10.** `C` is now the class of sofic groups. It is closed under wreath products (Hayes and Sale, https://arxiv.org/abs/1608.02610, Theorem 1.1; also `gkp-wreath-permanence-theorem`). If `L` is sofic, `S(B) wr L` is sofic, and every homomorphism from `B wr L` to a sofic group factors through it. Let `r != 1` be in `R(L)`. For every `x` in `L` the elements `b_x` and `r b_x r^(-1) = b_(rx)` have the same image in `S(B wr L)`. So
row 9 applies, and `~` contains the relation "same coset of `R(L)`". So the map to `S(B wr L)` factors through `B^ab wr S(L)`, because `R(L)` acts trivially on the places of `L/R(L)` and is killed. This group is sofic, so it is `S(B wr L)`. QED
