---
rg: 2
id: nonsofic-f-x-f-actions-have-lipschitz-certificates-proof
kind: route
title: Convexity of the space of models by disjoint unions, then Kantorovich duality and the minimax theorem; suspension flows for the last item
target: nonsofic-f-x-f-actions-have-lipschitz-certificates
requires: []
---

Sofic means: `L^oo(Y,mu) x| G` has a trace preserving embedding into an ultraproduct of matrix algebras `M_n` with normalized trace that sends `L^oo` into the diagonal and the group elements to permutations (Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4; the trace is explicit in Kun and Thom, https://arxiv.org/abs/2608.06222, Definition 2.2). Factors of sofic actions and their restrictions to subgroups are sofic: restrict the embedding.

## 1. Three quantities

For a probability measure `l` on `M_n` let `W_D` be the Wasserstein distance of the pseudometric `D`. Put

- `p_n = min over x of [ sum_i D(a_i x, x) + def(x) ]`,
- `v_n = min over l of [ sum_i W_D((a_i)_* l, l) + integral of def dl ]`.

`M_n` is compact, `D` and `def` are continuous on it, and `F` acts by homeomorphisms, so the minima exist.

**Lemma 1.** The action is sofic if and only if `inf_n p_n = 0`.

*Proof.* Let the action be sofic and `e > 0`. Take a finite Borel partition `Q` of `Y` into sets of diameter less than `e`. For some large `n` there are permutations `s_j`, `t_i` of `V = {1,...,n}` for the generators `b_j`, `a_i`, and a partition `(A_q)` of `V`, such that the commutators `[t_i,s_j]` are within `e` of the identity, `|A_q|/n` is close to `mu(q)`, and `|A_q meet s_j^(-1) A_r|/n` is close to `mu(q meet b_j^(-1) r)`, and the same for `t_i`, `a_i`. Choose `y_q` in `q` and let `f = y_q` on `A_q`. If `v` is in `A_q` and `s_j v` in `A_r`, and `mu(q meet b_j^(-1) r) > 0`, then there is `y` in `q` with `b_j y` in `r`, so `d(f(s_j v), b_j f(v)) <= e + w(e)` with `w` a common modulus of continuity of the generators. The other `v` have small proportion. So `def(x)` is small, and likewise `(1/n) sum_v d(a_i f(v), f(t_i v))` is small. With `t = t_i` in the definition of `D` we get that `D(a_i x, x)` is small.

Conversely let `x_l` be points with `sum_i D(a_i x_l, x_l) + def(x_l) -> 0`, and let `t_i` be optimal for `D(a_i x_l, x_l)`. The `t_i` and `s_j` commute asymptotically, so `(u,u') -> u(t) u'(s)` is an asymptotic homomorphism of `G`. The labelling `f` is asymptotically equivariant for the generators, hence for each element of `G`, by uniform continuity. And `f_* u_n -> mu`. Take the product with the action of `G` on finite quotients of `G` that separate more and more elements, with `f` depending on the first coordinate only. Then every `g != 1` has asymptotically no fixed points. The maps `h -> h o f` for `h` in `C(Y)` and `g -> ` permutation define an embedding of the required kind on `C(Y) x|_alg G`, and it extends to the von Neumann algebra because it preserves the trace. ∎

**Lemma 2.** `inf_n p_n = 0` if and only if `inf_n v_n = 0`.

*Proof.* `v_n <= p_n`: take `l` a point mass. Let `l` have value less than `e` on `M_n`. The value is continuous in `l` for the weak topology, so we may assume `l = (1/N) sum_r delta_(x_r)`, a list of `N` points with repetitions. By Birkhoff's theorem `W_D((a_i)_* l, l) = (1/N) sum_r D(a_i x_r, x_(q_i(r)))` for a permutation `q_i` of the list. Let `x` in `M_(nN)` be the disjoint union of the `x_r`. Map the `r`-th copy to the `q_i(r)`-th copy by an optimal permutation. This gives `D(a_i x, x) <= W_D((a_i)_* l, l)`. And `def(x) <= (1/N) sum_r def(x_r)`, because `W( . , mu)` is convex. So `p_(nN) < e`. ∎

## 2. Item 1

By Kantorovich-Rubinstein, `W_D((a_i)_* l, l)` is the maximum of `integral of (phi o a_i - phi) dl` over 1-Lipschitz `phi`. So

`v_n = min_l max_phi integral of [ sum_i (phi_i o a_i - phi_i) + def ] dl`.

Fix a point and let the `phi_i` vanish there; this changes nothing. The set of such `k`-tuples is convex and compact in the uniform norm (Arzela-Ascoli), the set of `l` is convex and weakly compact, and the integral is affine and continuous in each variable. By the minimax theorem

`v_n = max_phi min_x [ sum_i (phi_i(a_i x) - phi_i(x)) + def(x) ]`.

By Lemmas 1 and 2 the action is not sofic if and only if `c = inf_n v_n > 0`, which is item 1. ∎

## 3. Item 2

`F'` is residually finite and every action of a free group is sofic (Paunescu, Corollary 3.7). So there are points `x_l` in `M_(n_l)` with `def(x_l) -> 0` such that the proportion of points `v` whose ball of radius `R + 1` in the Schreier graph is a tree tends to 1. Then `L_R(x_l)` tends to the law of the labelled tree ball `(w y)_w`, `|w| <= R`, with `y` distributed by `mu`. For `a_i x_l` the limit is the law of `(a_i w y)_w = (w a_i y)_w`, which is the same law, since `a_i` commutes with `F'` and preserves `mu`. By uniform equicontinuity `phi_(i,n_l)(a_i x_l) - phi_(i,n_l)(x_l) -> 0`, so the left side in item 1 tends to 0 along `x_l`. ∎

## 4. Item 3

Let `G` act on `(X,mu)`, not sofic. Put `Z = X x [0,1)^k x [0,1)^m` with the product measure. For real `t` let `A_i(t)` add `t` to the `i`-th coordinate `r` of the first cube, replace it by the fractional part of `r + t`, and act on `X` by `a_i` to the power `floor(r + t)`. This is a measure preserving flow with `A_i(1) = a_i` on `X` and the identity on the cubes. Define `B_j(t)` in the same way with `b_j` and the second cube. `A_i(t)` and `B_j(t')` commute, because they use different coordinates and `a_i`, `b_j` commute on `X`.

For `N >= 1` let `T_N` be the action of `G` on `Z` in which `a_i` acts as `A_i(1/N)` and `b_j` as `B_j(1/N)`. The elements `a_i^N` and `b_j^N` generate a subgroup that is isomorphic to `G`, with these elements as free generators of the two factors, and `T_N` restricted to it is the given action on `X` times the trivial action on the cubes. That one has the factor `X`, so it is not sofic, and `T_N` is not sofic. For `N -> oo` the maps `A_i(1/N)` and `B_j(1/N)` tend weakly to the identity. `Z` is standard and atomless, so all this can be moved to any fixed standard atomless space. ∎
