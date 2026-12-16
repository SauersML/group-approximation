---
rg: 2
id: op-squarepeg-local-index-of-wild-set-proof
kind: route
title: Cut and paste inscribed polygons at good points and compare total counts
target: op-squarepeg-local-index-of-wild-set
requires: [op-squarepeg-mod2-count-lemma]
---
All polygons are closed inscribed polygons. *Points* of `T` not in `B` are called good. A simple closed polygon is locally monotone, so by
item 3 of the lemma its total count is `1` and it has no arbitrarily small cyclic squares.

**(M) Monotonicity near good points.** Let `y` be good, `J.v` strictly increasing on `(y-3d, y+3d)`. If a polygon has mesh `< d`,
then `c.v` is strictly increasing on `(y-d, y+d)`, since the vertices near `y` are values of `J` at increasing parameters.

**(S) Location of small squares.** Let `N` be an open neighbourhood of `B` in `T`. There are `e_N > 0` and `d_N > 0` such that for
every simple polygon with mesh `< d_N`, each cyclic square of size `<= e_N` has all its parameters in `N`. Otherwise there
are simple polygons `c_n` with mesh tending to `0` and cyclic squares of `c_n`, not in `N`, with size tending to `0`. As
`c_n -> J` uniformly and `J` is injective, along a subsequence the four parameters tend to one point `y`. If `y` is in `B`, they
are in `N` for large `n`. If `y` is good, they lie for large `n` on an arc on which `c_n.v` is strictly monotone, which
is impossible (Step 3 in the proof of the lemma). If `N` is the disjoint union of open sets `N_1, N_2` with `N_1 n B`
and `N_2 n B` compact, the same argument shows that the four parameters are all in `N_1` or all in `N_2`, after decreasing `e_N, d_N`.

**(E) Independence of the size.** Let `0 < e < e' <= e0`. For every sequence of polygons `c_n` with mesh tending to `0`, for large `n`
no cyclic square of `c_n` has size in `[e, e']`: a limit would be a cyclic square of `J` of such a size (the
zeros in `Ybar \ Y` have size `0`).

**(H) Hybrids.** Let `O` be a finite union of open arcs of `T` whose ends are good, or `O = T`, or `O` empty. Let `c_n` and
`c'_n` be two sequences of simple polygons with mesh tending to `0`. Let `c''_n` be the polygon whose
vertex parameters are those of `c_n` in `O` and those of `c'_n` in `T \ O`. Its mesh tends to `0`. For large `n` it is
simple: otherwise, for infinitely many `n`, `c''_n(t) = c''_n(t')` with `t != t'`, and along a subsequence `t, t'` tend to one point `y`. If `y`
is in `O` or in the interior of `T \ O`, then near `y` the polygon `c''_n` agrees with `c_n` or with `c'_n` for large `n`, and these are simple. If `y` is an
end of an arc of `O`, it is good, and (M) gives a contradiction. (Parameters are affine on each step in all three polygons, so they agree
as parametrised curves on common steps.)

**Definition of `i_J(K)`.** Let `K` be relatively open and closed in `B`. If `K` is empty put `i_J(K) = 0`. (Then property 1 is (S) for the complement of the closure of `N`.) Otherwise let `O` be the
`r`-neighbourhood of `K` in `T`, `r` small. If `K != T`, then for small `r` this is a finite union of open arcs whose ends have
distance exactly `r` from `K` and a positive distance from `B \ K`; so the ends are good and the closure of `O` does not meet `B \ K`. (If `O = T` for all small `r`, then
`K = T`.) Let `N_1` be an open neighbourhood of `K` with closure in `O`, and `N_2` one of `B \ K` with closure in the interior of `T \ O`. (If `K = T`
put `O = N_1 = T`, `N_2` empty.) Let `e1 <= e0` be the number from (S) for `N = N_1 u N_2`. For `e <= e1` and a sequence `c_n` of simple
polygons with mesh tending to `0` let `a_1(c_n), a_2(c_n)` be the counts of cyclic squares of `c_n` of size `<= e` with parameters in `N_1`,
`N_2`. For large `n`, all cyclic squares of size `<= e` are in one of these two sets, `e` is admissible for `J` and for `c_n`, and
`I_e(c_n) = I_e(J)` by item 2. As the total is `1`:

`a_1(c_n) + a_2(c_n) = 1 + I_e(J)` for large `n`.    (*)

Let `c'_n` be a second such sequence and `c''_n` the hybrid from (H). For large `n`, `c''_n = c_n` on a neighbourhood of the closure of `N_1`
and `c''_n = c'_n` on a neighbourhood of the closure of `N_2`. The count of a compact open set of zeros depends only on the curve near the
parameters that occur. So `a_1(c''_n) = a_1(c_n)` and `a_2(c''_n) = a_2(c'_n)`. With (*) for `c''_n` and for `c'_n`: `a_1(c_n) = a_1(c'_n)` for all large `n`.
This holds for any two sequences. If `a_1(c_n)` were not eventually constant, two subsequences with the constant values `0` and `1` would
contradict it. So for large `n` the number `a_1(c_n)` has a value independent of the sequence. By (E) it does not depend on `e <= e1`. If `N`
is another open neighbourhood of `K` whose closure does not meet `B \ K`, then by (S), applied to `(N n N_1) u N_2`, for small `e` and large `n` the squares of size `<= e` with parameters
in `N` or in `N_1` have them in `N n N_1`: such a square is not in `N_2`, if `N_2` is chosen disjoint from `N` and `N_1`. So the value does not depend on `N_1` either. Call it `i_J(K)`. This is
property 1.

**Property 2.** For disjoint `K, K'` take disjoint neighbourhoods; by (S) small squares in the union are in one of them; this gives additivity. For
`K = B`, `N_2` empty, (*) is `i_J(B) = 1 + I_e(J)` for small `e`; and `I_e(J)` is the same for all `e` in `(0, e0]`, because `J` has no
cyclic square with size in this range.

**Property 3.** If `K = T`, then `J' = S o J o f^(-1)` with a homeomorphism `f` of `T`, and the claim is clear: images under `S` of
simple inscribed polygons of `J` are, up to parametrisation, simple inscribed polygons of `J'`, and `F_{S o c}` is `F_c` followed by a linear isomorphism of `R^4` (as in
the proof of `op-squarepeg-paired-wild-arcs`, or directly: the alternating sum is transformed by the linear part, the two other entries by a factor
`k^2`; for orientation reversing `f` the cyclic order is reversed, which exchanges `t_1` and `t_3` and changes the sign of the third entry). In
general let `O` be as above and so small that `f` is defined near the closure of `O` and `J' o f = S o J` there. `f` maps good points to good points, since composition with `S`
and with a homeomorphism preserves local monotonicity (`(A z).v = z.(A^T v)`). So `f(O)` is a finite union of open arcs with good ends. Let `c_n` be simple polygons of `J` and
`c'_n` simple polygons of `J'`, mesh tending to `0`. Let `c''_n` be the polygon of `J'` whose vertex parameters are the images under `f` of those of `c_n` in
`O`, and those of `c'_n` in `T \ f(O)`. As in (H) it is simple for large `n`: near points of `f(O)` it is, up to parametrisation, the image under
`S` of `c_n`. More exactly it is `S o c_n o h_n^(-1)` there, where the homeomorphisms `h_n` agree with `f` at the vertices and are affine between them; `h_n -> f` uniformly. By (S), with one open set for
each arc of `O`, the four parameters of a small cyclic square near `K` are in one arc of `O`, on which `f` keeps or reverses the orientation; so its image is again a cyclic square. So the cyclic squares of small size of `c''_n` near `K'` are the
images under `S` of those of `c_n` near `K`, with the same count (the count is invariant under homeomorphisms of the parameters and under similarities). So
`i_{J'}(K') = i_J(K)`.

**Consequences.** If `i_J(B) = 0`, then `I_{e0}(J) = 1` by property 2, so the zero set of size `> e0` is not empty and has the count `1`. A Jordan curve without
cyclic squares has `I_e(J) = 0` for all `e`, so `i_J(B) = 1`.
