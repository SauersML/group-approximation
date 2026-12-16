---
rg: 2
id: unlabelled-cayley-soficity-gives-finite-by-sofic-proof
kind: route
title: A Cayley graph whose generators are full preimages forgets the extension
target: unlabelled-cayley-soficity-gives-finite-by-sofic
requires: []
---

Cayley graphs have edges `{g, gs}`. Let `p : G -> Q` be the quotient map and `S_Q` a finite symmetric generating set of `Q` without `1`. Put `S = p^(-1)(S_Q with 1)` without `1`. It is finite because `N` is finite, it is symmetric, and it generates `G`, since it contains `N` minus `1` and all lifts of the elements of `S_Q`.
In the same way `S' = ((S_Q with 1) x N)` without `(1,1)` is a finite symmetric generating set of `Q x N`.

Two different elements `g,h` of `G` are adjacent in `Cay(G,S)` exactly when `p(g)^(-1)p(h)` is in `S_Q` or equals `1`. This depends only on `p(g)` and `p(h)`. The same description holds for `Cay(Q x N, S')` and the projection to `Q`. All fibres of both maps to `Q` have `|N|` elements. So any bijection
`G -> Q x N` that commutes with the maps to `Q` is an isomorphism of unlabelled graphs from `Cay(G,S)` to `Cay(Q x N, S')`.

Let `Q` be sofic. Then `Q x N` is sofic, as a direct product of two sofic groups.

*A sofic group `K` with a finite symmetric generating set `S'` has a sofic unlabelled Cayley graph.* Let `V` be a finite set with a sofic approximation of `K`, that is, permutations `s_V` for `s` in `S'` such that for a fixed radius `r` and all but a small fraction of `v` in `V`, words `u,u'` of length at most `r+1` in `S'` satisfy `u_V v = u'_V v` exactly when `u = u'` in `K`. Join `v` to `s_V v` for all
`s` in `S'`, delete loops and merge parallel edges. The result is a finite simple graph of degree at most `2|S'|`. At all but a small fraction of the vertices its `r`-ball is isomorphic to the `r`-ball of the graph on `K` with edges `{g, sg}`, and inversion carries that graph to `Cay(K,S')`. Let the fraction tend to `0` and `r` to infinity.

So `Cay(Q x N, S')`, and with it the isomorphic graph `Cay(G,S)`, is sofic as an unlabelled graph. Under (U), `G` is sofic. QED

## Remark: Cayley graphs with only translations as automorphisms

*Let `X = Cay(G,S)` have no automorphisms besides left translations, and let finite graphs `X_n` converge to `X`. Then `G` is sofic.*

There is an `R` such that every automorphism of the ball `B(1,R)` fixing `1` fixes `B(1,1)` pointwise. Otherwise, by compactness, automorphisms of larger and larger balls that fix `1` and move a neighbour of `1` would converge to a nontrivial automorphism of `X` fixing `1` (compare Thom, https://arxiv.org/abs/2502.06144, Lemma 3).
Call a vertex `w` of `X_n` good if there is an isomorphism `q_w` from `B(1,R)` to `B(w,R)` with `q_w(1) = w`, and then give the edge from `w` to `q_w(s)` the label `s`. By the choice of `R` this does not depend on `q_w`. Let `q` be an isomorphism from `B(1,R+r)` to `B(v,R+r)` with `q(1) = v`. For `g` in `B(1,r)` the map `x -> q(gx)` is an isomorphism from `B(1,R)` to
`B(q(g),R)`, so `q(g)` is good and the edge from `q(g)` to `q(gs)` has the label `s`. So `q` respects labels on the `r`-ball. The proportion of such `v` tends to `1` for every `r`. Hence the graphs `X_n` with these labels converge to the labelled Cayley graph, and `G` is sofic. QED
