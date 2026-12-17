---
rg: 2
id: two-slow-spins-relax-slowest-without-frustration-proof
kind: route
title: "Multiply the ferromagnet by a signed copy: for each fixed product configuration the pair is again a ferromagnet, and FKG gives the sign; concavity of the conductances turns sign comparison into monotonicity"
target: two-slow-spins-relax-slowest-without-frustration
requires: []
---

Notation as in the claim. `P_+`, `E_+` belong to the bonds `J_e >= 0`, and `P_eps`, `E_eps` to the bonds `eps_e J_e`. Write `s^a` for `s` with spin `a` flipped.

## 0. The averaged chain

For a configuration `z` of the slow spins let

    W(z) = sum w(s),     C_a(z) = r_a sum w(s) w(s^a)/(w(s)+w(s^a)),

both sums over all `s` that agree with `z` on `S`. The averaged chain is reversible with weights `W` and has conductance `C_a(z)` between `z` and `z^a`. That the gap converges to its gap: the Dirichlet form is `D_S(f) + rho D_F(f)`, where the rates outside `S` carry the factor `rho`. As `rho` grows, the minimum of the quotient rises to the minimum over the functions with `D_F(f) = 0`. These are the functions of `z`, because the fast spins can reach every configuration for fixed `z`. The same holds for odd functions.

## 1. From signs to monotonicity (any `S`)

Fix the rates. For a positive weight `w` with `w(-s) = w(s)` let `gap(w)` be the odd gap of its averaged chain. For a number `l` the condition `gap(w) >= l` says

    sum over edges of C_a(z) (f(z)-f(z^a))^2  -  l sum_z W(z) f(z)^2  >=  0     for all odd f.

`(p,q) -> pq/(p+q)` is concave and homogeneous, so `C_a` is a concave function of `w`, and `W` is linear in `w`. Hence for each `l` the set of `w` with `gap(w) >= l` is a convex cone.

Up to a positive factor, `w(s)` is the product over the bonds of `1 + t_e s_x s_y`, with `t_e = tanh J_e`. It is affine in each single `t_e`. Therefore, on the box of all `t` with `|t_e| <= T_e`, `gap >= min` over the corners: move one coordinate after the other to an end of its interval, and on each segment the gap is at least the smaller of its two end values.

Let `0 <= J'_e <= J_e` for all `e`. The point `J'` lies in the box of `J`. If the corner "all signs +" has the smallest odd gap among the corners, then `gap(J') >= gap(J)`. This is the reduction. It remains to prove statement 1 for `|S| <= 2`.

## 2. One slow spin

Let `a` be a vertex, `h(s) = sum_y J_ay s_y` and `h_eps(s) = sum_y eps_ay J_ay s_y`. We show

    (1)     E_eps[1/cosh^2 h_eps]  >=  E_+[1/cosh^2 h].

Sum over `s_a` first. With `v(s) = exp(sum J_xy s_x s_y)` over the bonds that do not touch `a`, and `v_eps` in the same way, the right side is `N/D` with `N = sum v/cosh h` and `D = sum v cosh h`, sums over the configurations of the other spins. The left side is `N_eps/D_eps`. So (1) says that

    N_eps D - N D_eps = sum over s, u of v(s) v_eps(u) ( cosh h(s)/cosh h_eps(u) - cosh h_eps(u)/cosh h(s) )

is not negative. Put `u_y = s_y c_y` with `c_y = ±1`, and sum over `s` for fixed `c`.

* `v(s) v_eps(u) = exp( sum J_xy (1 + eps_xy c_x c_y) s_x s_y )`. All coefficients are `0` or `2 J_xy`. This is a ferromagnet in `s`.
* `X := h(s) + h_eps(u) = 2 sum of J_ay s_y` over the `y` with `eps_ay c_y = 1`, and `Y := h(s) - h_eps(u) = 2 sum of J_ay s_y` over the other `y`. Both are increasing in `s`.
* The bracket equals `F(X,Y) = 2 sinh X sinh Y / (cosh X + cosh Y)`.

**The mixed derivative of `F` is positive.** With `p = cosh X`, `q = cosh Y`,

    F_Y = 2 sinh X (1 + pq)/(p+q)^2,
    F_XY = 2 ( (2q^2-1)(p^2-1) + 2q(p-1) + (q+1)^2 ) / (p+q)^3  >  0.

`F` is odd in `X` and odd in `Y` and vanishes for `X = 0` or `Y = 0`. So

    F(X,Y) = integral over a, b > 0 of F_XY(a,b) g_a(X) g_b(Y) da db,     g_a(X) = sign(X) 1(|X| > a).

(For `X, Y > 0` this is the fundamental theorem of calculus, and both sides are odd in each variable.) The functions `g_a(X(s))` and `g_b(Y(s))` are increasing in `s`, and their means are 0 by the symmetry `s -> -s`. By the FKG inequality for the ferromagnet in `s` the mean of their product is not negative. Hence the mean of `F(X,Y)` is not negative, for each `c`. This proves (1).

For `S = {a}` the averaged chain on `{+1,-1}` leaves each state at rate `r_a E[1/cosh^2 h_a]/2`. So its gap is `r_a E[1/cosh^2 h_a]`, and statement 1 follows.

## 3. Two slow spins

Let `S = {a,b}`. An odd function on `{±1}^2` is given by `x = f(+,+)` and `y = f(+,-)`. By the global flip the two edges in direction `a` have the same conductance, and also the two edges in direction `b`. Divide all weights by the partition function. Then with `p = P(+,+)`, `q = P(+,-)`, `2p + 2q = 1`,

    D(f) = 2 c_a (x+y)^2 + 2 c_b (x-y)^2,      V(f) = 2p x^2 + 2q y^2,      c_a = r_a E[1/cosh^2 h_a]/8,

and `c_b` in the same way. (For the last equation: summed over the pair `s, s^a`, the probability is `v 2cosh h`, and the conductance is `r_a v/(2 cosh h)`.) By (1),

    c_a(eps) >= c_a(+),     c_b(eps) >= c_b(+).

By Griffiths, `|E_eps[s_a s_b]| <= E_+[s_a s_b]`, that is, `q(eps) >= q(+)` and `p(eps) >= q(+)`.

Let `(x,y)` be any odd function other than zero.

* If `x^2 >= y^2`, then `V_eps(x,y) = x^2 - 2q(eps)(x^2-y^2) <= x^2 - 2q(+)(x^2-y^2) = V_+(x,y)`, and `D_eps(x,y) >= D_+(x,y)`.
* If `y^2 > x^2`, compare with the function `(y,x)` for the ferromagnet. `D` does not change when `x` and `y` are exchanged, so `D_eps(x,y) >= D_+(y,x)`. And `V_eps(x,y) = y^2 - 2p(eps)(y^2-x^2) <= y^2 - 2q(+)(y^2-x^2) = V_+(y,x)`.

In both cases `D_eps/V_eps` is at least the odd gap of the ferromagnet. This is statement 1, and statement 2 follows by Section 1. It speaks about the gap itself, because for a connected ferromagnet the gap of the full chain is its odd gap for all rates, and both converge as in Section 0. If the bonds do not connect `G`, use continuity in the bonds. ∎
