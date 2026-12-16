---
rg: 2
id: op-squarepeg-local-index-of-wild-set
kind: claim
title: The parity of the squares lost in the limit is a similarity invariant of the germ of the curve along its wild set
---
**Setting.** `J: T -> C` is a Jordan curve, `B` its wild set (the closed set of parameters at which `J` is not locally
monotone). `F_c`, cyclic squares, their sizes and the count `I_e` are as in `op-squarepeg-mod2-count-lemma`. An *inscribed
polygon* of `J` is given by parameters `t_1, ..., t_N` in cyclic order and is the closed polygon `c` through
`J(t_1), ..., J(t_N)`, affine on each step; its mesh is the longest step. By item 5 of the lemma there are simple inscribed
polygons of arbitrarily small mesh.

Assume that for some `e0 > 0` the curve `J` has **no cyclic square of size `<= e0`** (for example none at all).

**Statement.** To every relatively open and closed subset `K` of `B` belongs a number `i_J(K)` in `Z/2` with the
following properties.

1. Let `N` be an open neighbourhood of `K` whose closure does not meet `B \ K`. There is `e1 > 0` such that for all `e` in
   `(0, e1]` and every sequence of simple inscribed polygons `c_n` of `J` with mesh tending to `0`: for all large `n`
   the cyclic squares of `c_n` with size `<= e` and all parameters in `N` have the count `i_J(K)` mod 2 (with
   multiplicity).
2. `i_J(K u K') = i_J(K) + i_J(K')` for disjoint `K, K'`, and `I_e(J) = 1 + i_J(B)` for `0 < e <= e0`.
3. Let `J'` be another Jordan curve without cyclic squares of size `<= e0'`, `K'` relatively open and closed in its
   wild set, `f` a homeomorphism from a neighbourhood of `K` in `T` to a neighbourhood of `K'` with `f(K) = K'`, and
   `S` a similarity of the plane, possibly orientation reversing, with `J' o f = S o J` near `K`. Then
   `i_{J'}(K') = i_J(K)`.

**Consequences.** If `i_J(B) = 0`, then `J` has a cyclic square, in fact an odd number of them of size `> e0`, counted with multiplicity.
A Jordan curve without cyclic squares has `i_J(B) = 1`. The number `i_J(B)` is exactly what is lost when a smooth curve
is replaced by a continuous one, as far as counting mod 2 goes: it depends only on the shape of `J` near the points
where `J` is wild, at arbitrarily small scale. It can be `1`: see `op-squarepeg-spiral-loses-odd-count`, where `B` is one point.
