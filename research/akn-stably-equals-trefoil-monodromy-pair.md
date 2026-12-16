---
rg: 2
id: akn-stably-equals-trefoil-monodromy-pair
kind: claim
title: AK(n) is stably Andrews--Curtis equivalent to the two-generator pair b = W^-1 a W, a^-1 b = W^-1 b W with W an explicit product along the trefoil monodromy
distinct_from:
  ak3-is-stably-ac-trivial: that asks whether AK(3) is stably trivial; this replaces AK(3) by another rank-two pair in the same stable class and decides nothing.
  short-balanced-trivial-presentations-are-trivial-or-ak3: that classifies pairs of total length at most 13 without stabilization; this is an equivalence through extra generators, for every n.
artifacts:
  - research/artifacts/op-twodim/qn-to-akn-rank-two-paths.py
---

Let `F` be free on `a, b`, and let `alpha` be the automorphism `a -> b`, `b -> a^-1 b`. For `n >= 1` put

`W_n = a . alpha(a) . alpha^2(a) ... alpha^n(a)`.

**Claim.** The presentation `AK(n) = <x, y | xyx = yxy, x^n = y^(n+1)>` can be carried to

`Q(n) = <a, b | W_n^-1 a W_n = b, W_n^-1 b W_n = a^-1 b>`

by the moves (AC1)-(AC5) of `stable-andrews-curtis-conjecture`. So `AK(n)` is stably Andrews--Curtis
trivial if and only if `Q(n)` is.

**The case n = 3.** `W_3 = a b a^-2 b`. Up to cyclic permutation the relators of `Q(3)` are
`b a^-2 b a^2 b^-1 a^-1` and `b^-1 a b a^-2 b a b^-1 a^-1`, of total length 17.

**What it is.** The trefoil group `<x, y | xyx = yxy>` is the mapping torus of `alpha`, with `x` acting
as the stable letter, and the second relator of `AK(n)` becomes `W_n x`.

**Known context (searched 2026-12-15).** Craggs, *On finite presentations for groups*, Proc. AMS 78
(1980), Theorem A, turns every balanced presentation with `n` generators into one of the form
`y_i = beta(y_i)` with `beta` an automorphism of a free group of rank `2n`. Such presentations for
monodromies of fibred knots are the starting point of Calegari's homotopy 4-spheres, which
arXiv:2411.10051 shows to be standard. That result does not cover `Q(n)`: its automorphism is `alpha`
followed by conjugation by `W_n`, not the trefoil monodromy itself.

For `n = 3` another stable partner of rank 2 was known: Myasnikov, Myasnikov and Shpilrain,
arXiv:math/0302080, Proposition 1.2 (read by the reviewer of this proof), obtained by the same method of
adding one generator and eliminating another. The pair there is different. The family `Q(n)` was not
found in a short search, and the result is elementary.

**No new starting point for n = 3 (2026-12-15).** For `n = 1, 2, 3` the pairs `Q(n)` and `AK(n)` are already
joined in rank 2, without extra generators, by multiplying one relator by a conjugate of the other relator or
of its inverse, together with automorphisms of `F(a, b)`. The script in `artifacts` finds a path with 6, 2 and
4 multiplications and replays it. For `n = 3` the pairs on the path have total length 15, 14, 15, 15, 13. So a
search from `Q(3)` that also uses automorphisms explores the same component as one from `AK(3)`. For `n = 4` a search of 5 seconds
with total length at most 24 found no path, which decides nothing.
