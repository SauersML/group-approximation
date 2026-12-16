---
rg: 2
id: thompson-f-not-uniformly-nonamenable-proof
kind: route
title: "Cheeger constants are upper semicontinuous on marked groups, and an amenable group is a limit of F"
target: thompson-f-is-not-uniformly-nonamenable
requires: [free-metabelian-group-is-a-limit-of-thompson-f, thompson-f-is-not-amenable]
---

`F` is not amenable by `thompson-f-is-not-amenable`. It remains to find the generating sets. Let `(U_n, V_n)` be the generating pairs of `free-metabelian-group-is-a-limit-of-thompson-f`, with limit the free metabelian group `Q = F_2/F_2''`. For `k = 2` take `Z_n = {U_n, V_n}`. For `k > 2` fix words
`w_3, ..., w_k` in `x, y` such that `x, y, w_3, ..., w_k` have different images in `Q`, and add the elements `w_i(U_n, V_n)`. For large `n` this gives `k` different elements, and the marked
groups converge to `Q` with the generators `x, y, w_3, ..., w_k`.

`Q` is solvable, so it is amenable. Given `epsilon > 0`, choose a finite set `A` in `Q` whose inner boundary has at most `epsilon |A|` elements, and a radius `R` such that the ball `B(R)` of `Q` contains `A` and its neighbours.
For large `n` the ball of radius `R` in the Cayley graph of `(F, Z_n)` is isomorphic to `B(R)` as a labelled graph. The copy of `A` in it has the same size and the same boundary. So the Cheeger constant of `(F, Z_n)` is at
most `epsilon`. This is Proposition 13.1 and Corollary 13.2 of the paper of Arzhantseva and others. The indicator function of `A` shows in the same way that the norm of the simple random walk is at least `1 - epsilon`. QED
