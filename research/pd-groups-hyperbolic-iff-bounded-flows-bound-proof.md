---
rg: 2
id: pd-groups-hyperbolic-iff-bounded-flows-bound-proof
kind: route
title: Duality turns degree n-2 into degree 2, where bounded primitives of bounded cocycles are the same as linear filling of loops
target: pd-groups-hyperbolic-iff-bounded-flows-bound
requires: []
---

## 1. Linear filling of loops gives hyperbolicity

Let `G` be a group of type `FP_2` over `Z`. Then `G` acts freely and cocompactly on a connected 2-complex `X` with `H_1(X; Z) = 0`, whose
1-skeleton is a Cayley graph: the module of 1-cycles of the Cayley graph is finitely generated, each generator is a sum of loops,
and one attaches 2-cells along the translates of these finitely many loops.

Chains have real coefficients and the `l^1`-norm `|.|`. For an edge loop `gamma` of length `len(gamma)` let `A(gamma)` be the infimum of `|c|` over
2-chains `c` with boundary `gamma`.

**Lemma 1.** If there is a constant `C` with `A(gamma) <= C len(gamma)` for all loops, then `G` is word-hyperbolic.

*Proof.* *Rectangle inequality.* Let `gamma` be the concatenation of paths `a_1, a_2, a_3, a_4`, let `d_1 = d(a_1, a_3)` and `d_2 = d(a_2, a_4)`. Then
`A(gamma) >= d_1 d_2 / N^2`, where `N` bounds the lengths of the boundary loops of the 2-cells. Indeed put `f = min(d(., a_1), d_1)` and
`h = min(d(., a_2), d_2)` on vertices. For an oriented edge `e` from `x` to `y` put `theta(e) = (f(x)+f(y))/2 * (h(y)-h(x))`. On `a_1` one has `f = 0`,
on `a_2` and `a_4` the function `h` is constant, and on `a_3` one has `f = d_1` while `h` goes from `0` to `d_2`. So `theta(gamma) = d_1 d_2`. On the boundary
loop of a 2-cell, `f` may be replaced by `f` minus its value at one vertex, because the sum of `h(y)-h(x)` around a loop is 0. As `f` and
`h` are 1-Lipschitz, `|theta(boundary of a cell)| <= N^2`. So `d_1 d_2 = theta(boundary c) <= N^2 |c|` for every filling `c`.

*Bigons are thin.* Let `alpha, beta` be geodesics from `o` to `o'`, parametrized by the distance from `o`, and `h(t) = d(alpha(t), beta(t))`. This
function is 2-Lipschitz and vanishes at the ends. Fix `M` with `M/(2 N^2) > 4C` and suppose `h(t_0) > M`. Let `[t_1, t_2]` be a maximal interval of integers
around `t_0` on which `h >= M`. It does not contain an end of the bigon, where `h = 0`. So `h(t_i) <= M+2`. Put `T = t_2 - t_1`. Join `alpha(t_i)` to
`beta(t_i)` by a geodesic `s_i`. The loop formed by `alpha[t_1,t_2], s_2, beta[t_1,t_2], s_1` has length at most `2T + 2M + 4`. For `s, s'` in the interval,
`h(s) <= d(alpha(s), beta(s')) + |s-s'| <= 2 d(alpha(s), beta(s'))`, so the first pair of opposite sides has distance at least `M/2`. A point of
`s_i` has distance from `o` within `h(t_i)/2` of `t_i`, so the second pair has distance at least `T - M - 2`. If `T > M+2`, the rectangle inequality gives
`(M/2)(T-M-2)/N^2 <= C(2T+2M+4)`. Since `M/(2N^2) > 4C`, this bounds `T` by a constant. So `h(t_0) <= M + 2 + 2T` is bounded.

The same argument applies to the graph in which every edge is divided into two. A loop there is, up to backtracking, a loop of the
old graph, so linear filling persists, and `N` doubles. This covers bigons whose ends are vertices or midpoints of edges, and a bigon with
other ends can be moved to such ends at bounded cost. A group whose Cayley graph has uniformly thin geodesic bigons is hyperbolic (P. Papasoglu, *Strongly geodesically automatic groups are
hyperbolic*, Invent. Math. 121 (1995)). QED

## 2. Degree two

**Lemma 2.** Let `G` be of type `FP_2`. Then `G` is hyperbolic if and only if `H^2(G; l^oo(G)) = 0`.

*Proof.* Extend the cellular chains of `X` to a free resolution of `Z` by a free module mapping onto the 2-cycles. In degrees `i <= 2` the
equivariant cochains with values in `l^oo(G)` are the bounded real cochains on the `i`-cells of `X`. A 2-cocycle is a bounded cochain `omega` that vanishes
on the space `Z_2` of finite real 2-cycles.

Let `H^2(G; l^oo(G)) = 0`. Then the coboundary maps the Banach space of bounded 1-cochains onto the Banach space of bounded 2-cocycles. By the
open mapping theorem there is `C` such that every such `omega` is the coboundary of some `theta` with `|theta|_oo <= C |omega|_oo`. Let `gamma` be a loop
and `c` a filling. By Hahn--Banach, `A(gamma)`, the norm of `c` modulo `Z_2`, is the maximum of `omega(c)` over cocycles `omega` of norm at most 1. As
`omega(c) = theta(gamma)`, we get `A(gamma) <= C len(gamma)`. Lemma 1 applies.

Let `G` be hyperbolic. Then it is finitely presented, and we may take `X` simply connected. There is `C` such that every real 1-boundary `b` has a
filling of norm at most `C |b|` (Gersten; Mineyev, cited in the claim, Theorem 7, (0) => (4')). Given a cocycle `omega`, put `theta(b) = omega(c)` for any
filling `c` of `b`. This is well defined and bounded by `C |omega|_oo |b|`. By Hahn--Banach it extends to a bounded functional on all 1-chains,
whose coboundary is `omega`. QED

## 3. Duality

A Poincare duality group of dimension `n` over `Z` is of type `FP`. For every `G`-module `M` one has `H^2(G; M) = H_(n-2)(G; M_w)`, where `w` is the
orientation character with values in `{1,-1}` and `M_w` is the twisted module. Multiplication by the function `w` is an isomorphism from
`l^oo(G)` to `l^oo(G)_w`. So `H_(n-2)(G; l^oo(G)) = H^2(G; l^oo(G))`, and Lemma 2 proves the theorem. QED
