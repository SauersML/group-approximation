---
rg: 2
id: brin-2v-determinant-bound-forces-finiteness-proof
kind: route
title: Bricks carry torsion of every order, and a full averaging idempotent would compare trace 1 with trace 1/3
target: brin-2v-determinant-bound-forces-finiteness
requires:
  - determinant-bound-forces-mod-p-trace-bound
  - micro-supported-determinant-bound-forces-finiteness
---
`G = nV` acts faithfully by homeomorphisms on `C^n`, where `C` is the Cantor set. Every nonempty open set contains a brick
`B`, a product of `n` cylinders.

**Item 1.** Let `p` be a prime and `m >= 2` an integer prime to `p`. Cut `B` along the first coordinate into `m` bricks and
permute them cyclically by prefix replacement in the first coordinate, with the identity outside `B`. This is an element of
`nV` of order `m` that is the identity outside `B`. So item 2 of `micro-supported-determinant-bound-forces-finiteness` applies,
and item 1 there gives stable finiteness of `K[G]` for every `K` of characteristic `p`. For automata: let `T` be an injective
`k`-linear automaton with alphabet `k^d`, `k` finite. By compactness the coordinate at `1` of `x` depends linearly on finitely
many coordinates of `T(x)`. Extend this linear map from the image to all patterns on these coordinates. This gives a linear
automaton `T_1` with `T_1 T = 1`. Linear automata with alphabet `k^d` form a ring isomorphic to `M_d(k[G])` or its opposite, so
stable finiteness gives `T T_1 = 1`, and `T` is surjective.

**Item 2** is item 3 of `determinant-bound-forces-mod-p-trace-bound`.

**Item 3.** The lift `P = (1 + g + g^2)/3` of `e` lies in `Z_(2)[2V]`, is idempotent, and has trace `1/3`. If `c e b = 1`, then
the idempotent `Q = 1` satisfies `Q' = c P' b`, so `1 = tau(Q) <= tau(P) = 1/3` by item 2 of
`determinant-bound-forces-mod-p-trace-bound`, a contradiction.

**The explicit matrix.** By Step 4 of the proof of that claim, `diag(1, 1 - e)` factors through one column over `F_2[2V]`. The
idempotent `diag(1, 1 - P)` has trace `5/3`, and `3` clears its denominators. With `r = 1`, `m = 2` and `q = 4 = 1 mod 3` the
quantitative form of item 1 gives a matrix in `M_3(Z[2V])`, invertible over `Q[2V]`, of determinant
`4^(1 - 5/3) = 4^(-2/3)`. ∎
