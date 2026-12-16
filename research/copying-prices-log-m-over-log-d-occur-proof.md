---
rg: 2
id: copying-prices-log-m-over-log-d-occur-proof
kind: route
title: "The L^p norm with m^p = d is invariant, bounds the length from below, and adds over copies like N^(1/p)"
target: copying-prices-log-m-over-log-d-occur
requires:
  - drift-bounds-the-price-of-separate-copies
---

**Preliminaries.** `V_d` is finitely generated (Higman). It maps any `n` disjoint cylinders that do not cover `C` to any other `n` such cylinders, in a given order, by changing prefixes: the complements are nonempty disjoint unions of cylinders whose numbers agree modulo `d - 1`, so after subdivision the numbers agree. In particular all `e_w`, `w` nonempty, are of the form
`v.e`, so they are in `Lambda`.

The formula for `v.f` does not depend on how finely `C` is divided, and defines an action. In `G = G_(d,m)` write elements as `(f,v)` with `(f,v)(f',v') = (f + v.f', vv')`. The conjugate of `(e,1)` by `(f,v)` is `(v.e,1)`, because `Lambda` is commutative. So the conjugates of `e` are the `v.e`.

**The norm.** Let `p = log d / log m` for `m >= 2`, so `m^p = d` and `p >= 1`; let `p = infinity` for `m = 1`. Then `||v.f||_p = ||f||_p`. For `m >= 2`, on the cylinder of `u'` the integral of `|v.f|^p` is `m^(p(|u'|-|u|)) d^(-(|u'|-|u|))` times the integral of `|f|^p` over the cylinder of `u`, and the factor is 1. For `m = 1` the action only permutes values. Also `||e||_p = 1`:
the integral of `|e|^p` is `m^p d^(-1) = 1`, and for `m = 1` the function `e` has values 0 and 1.

**Length from below.** For `(f,v)` in `G` we have `||f||_p <= |(f,v)|`. Indeed `||.||_p` of the first coordinate is 0 for generators in `V_d` and 1 for `e` and its inverse, and the first coordinate of a product `(f,v)(f',v')` has norm at most `||f||_p + ||v.f'||_p = ||f||_p + ||f'||_p`.

**Part 1.** Let `f_1,...,f_N` be conjugates of `e`. They are functions with values `>= 0` and norm 1. For `p < infinity`, `(sum f_i)^p >= sum f_i^p` pointwise, so `||sum f_i||_p >= N^(1/p) = N^alpha`. For `p = infinity` the norm is at least 1. Now use the lower bound for the length.

**Part 2.** The functions `e_(x_0 u)`, `|u| = k`, have disjoint supports, so they are independent. They are conjugates of `e`, and fully separate by the preliminaries, since their cylinders lie in the one of `x_0`; if `n` of them are given in an order, `V_d` maps them to any other `n` of them. Their sum has the value `m^(k+1)` on the cylinder of `x_0`, so it is `m^k e`, that is, the
element `e^(m^k)`. Its length is at most `m^k`, and at least `(d^k)^alpha = m^k` by part 1.

**Part 3.** Fix a letter `x_1 != x_0` and an element `s` of `V_d` with `s(x_1^i x_0 y) = x_1^(i+1) x_0 y` for all `i >= 1` and all `y`; there is one, since `s` can be prescribed as `x_1 y -> x_1 x_1 y` and extended to the complements, whose numbers of cylinders agree modulo `d-1`. Fix `h` in `V_d` that maps the cylinder of `x_0` to the one of `x_1 x_0` by
changing prefixes. Then `e_(x_1^i x_0) = s^(i-1) h . e`. Write `N = sum_(j <= k) c_j d^j` with `0 <= c_j < d` and `c_k > 0`. For every `j` and every `c < c_j` take the word `w = x_1^i x_0` with `i = dj + c + 1`, and the `d^j` copies `e_(wu)`, `|u| = j`. All these cylinders are disjoint, and they do not cover `C`. So these `N` copies are separate. The sum of the block of `w` is
`m^j e_w`, of length at most `m^j + 2(i-1)|s| + 2|h|`. The total length is at most `sum_j d (m^j + O(j+1)) = O(m^k)`, as `m >= 2`, and `m^k = (d^k)^alpha <= N^alpha`.

**Part 4.** *Actions.* `G` acts on `L^p(C)`, `1 <= p < infinity`, by `(f,v) xi = f + v.xi`, where `v` acts by the same formula, and by isometries. The drift of `f` in `Lambda` is `||f||_p`. For `m^2 = d` this is the Hilbert space `L^2(C)`, and `e` has drift 1. If `m = d`, then the integral of `v.f` is equal to that of `f`, so `(f,v) -> integral of f` is a homomorphism from `G` to the real numbers with value 1 at `e`; the
action on the line by translations has drift 1 for `e`.

*No other actions.* Let `G` act by isometries on a CAT(0) space, `t = tau(e)`. By Lemma 2 of `drift-bounds-the-price-of-separate-copies-proof` and the argument after it, there is a symmetric form `B` on `Lambda`, additive in each variable, with `B(f,f) = tau(f)^2`; it is invariant under `V_d`, as the drift is invariant under conjugation. So `B(e_w,e_w) = t^2` for all nonempty `w`, and `B(e_w,e_q)` has one value `r` for
all pairs of disjoint cylinders that do not cover `C`. Take such a pair `w, q`. Then `m r = B(m e_w, e_q) = sum_x B(e_(wx), e_q) = d r`. If `m != d`, then `r = 0`. In this case `m^2 t^2 = B(m e_w, m e_w) = sum_(x,y) B(e_(wx), e_(wy)) = d t^2`, since the cylinders of `wx` and `wy`, `x != y`, are disjoint and do not cover `C`. If also `m^2 != d`, then `t = 0`. []
