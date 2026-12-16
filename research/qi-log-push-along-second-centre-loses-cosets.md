---
rg: 2
id: qi-log-push-along-second-centre-loses-cosets
kind: route
title: Push by the logarithm of the distance along the second centre; a coset can only follow by a polynomial, and no polynomial stays near a logarithm
target: qi-kept-subgroups-contain-second-centre
requires: []
---
Lie algebras: `g` of `G`, `m` of `M`, `z` of `Z(G)`, `z_2` of `Z_2(G)`; `g_2 = [g,g]`. `D = d(z,w)`. We use two standard estimates: `|exp(q)| <= C (1+|q|)` for `q` in an abelian subalgebra, and `|exp(q)| <= C (1+|q|^(1/2))` for `q` in `g_2` that lies in `z`. (They are cases of the ball-box estimate, Theorem 2.3 in https://arxiv.org/abs/1308.3034v2.) Also `|g_1| <= C|g|` for the class `g_1` of `g` in `G/[G,G]`.

## 1. The map

Let `v` be in `z_2`. Then `[v,.]` maps `g` to `z`, and it vanishes on `g_2`, since `[v,[a,b]] = [[v,a],b] + [a,[v,b]] = 0`. So `[v,g]` depends only on `g_1`, it lies in `z` and in `g_2`, and `w^-1 exp(cv) w = exp(cv) exp(c[v,w_1])`.

Put `a(z) = log(2+|z|)` and `F(z) = exp(a(z)v)z`. Let `|w| <= |z|` and `c = a(z) - a(w) >= 0`. From `|z| <= |w| + D` we get `c <= log(1 + D/(2+|w|))`, so `c <= log(1+D)` and `c|w| <= D`. Hence

`|d(F(z),F(w)) - D| <= |w^-1 exp(cv) w| <= C (1 + c) + C (1 + (c|w|)^(1/2)) <= C (1 + D^(1/2))`.

So `F` is a quasi-isometric embedding. It is onto: for `w` in `G` the function `e -> log(2 + |exp(-e v) w|) - e` is continuous, positive at 0, and tends to minus infinity, since `|exp(-e v) w| <= |w| + C(1+e)`. For a zero `e` put `z = exp(-e v) w`; then `a(z) = e` and `F(z) = w`.

## 2. The choice of v

If `z` is not contained in `m`, choose `v` in `z` outside `m` and put `B = G`. If `z` is contained in `m`, choose `v` in `z_2` outside `m` and put `B = G/Z(G)`. In both cases let `m_B`, `v_B` be the images in the Lie algebra of `B`, and `M_B` the image of `M`; it is a closed connected subgroup. Then `v_B` is central and not in `m_B`.

## 3. The cosets are lost

`P = M_B exp(R v_B)` is a closed connected subgroup of `B`, and `M_B` has codimension 1 in it. Choose a chain of subalgebras from `m_B` through the Lie algebra of `P` to that of `B`, each of codimension 1 in the next. The usual coordinates of the second kind along this chain identify `B/M_B` with a vector space with coordinates `(q,r)`, such that

- `exp(e v_B)` acts by `(q,r) -> (q,r+e)`: it is central, and `r` is the coordinate for `v_B`, the last one before `M_B`;
- for `b` in `B` and `u` in the Lie algebra of `B` the point `exp(-tu) b M_B` has coordinates that are polynomials in `t`.

Suppose that `F(gM)` lies in the neighbourhood of radius `T` of `hM`, for some `g`, `h`. Choose `u` in `m`, not 0, and put `m(t) = exp(tu)` and `a(t) = log(2+|g m(t)|)`. As `M` is closed and not compact in direction `u`, `|m(t)| -> infinity`, and `|m(t)|` grows at most linearly. So

(1) `a(t) -> infinity` and `a(t) = O(log t)` for `t -> infinity`.

For every `t` there is a point of `hM` at distance at most `T` from `F(g m(t)) = exp(a(t)v) g m(t)`. Project to `B`, where the image of `v` is central. With `b` the image of `g^-1 h` and `m_B(t)` that of `m(t)` we get

`exp(-a(t) v_B) m_B(t)^-1 b M_B` lies in `K M_B` for a fixed compact subset `K` of `B`.

So the coordinates of this point of `B/M_B` are bounded. They are `(q(t), r(t) - a(t))`, where `(q(t),r(t))` are the coordinates of `exp(-t u_B) b M_B` and `r(t)` is a polynomial. But a polynomial `r(t)` with `r(t) - a(t)` bounded cannot exist, by (1). QED

(If `M = Z(G)`, then `M_B` is trivial and `r(t)` is constant; the argument is the same.)

## 4. The example in the claim

Let `G` be the model filiform group, `A = ad X` on the abelian ideal `V` spanned by `Y_1, ..., Y_s`, and write its elements as `z = exp(xX) exp(y)` with `y` in `V`. Then `z^-1 z' = exp((x'-x)X) exp(y' - e^(-(x'-x)A) y)`. Let `k_0(x) = log(1+x^2)`, let `k_i` be the integral of `k_(i-1)` from 0 to `x`, and `b(x) = sum over 0 <= i < s of (-1)^i k_i(x) Y_(i+1)`. Then `b' + Ab = k_0' Y_1` is bounded, so `b(x') - e^(-(x'-x)A) b(x)` is bounded for `|x'-x| <= 1`. Hence `f : exp(xX) exp(y) -> exp(xX) exp(y + b(x))` is Lipschitz for large distances. So is its inverse, which belongs to `-b`. So `f` is a quasi-isometry. The coset of `N = exp(span(X, Y_2, ..., Y_s))` that contains `z` is given by the coordinate `y_1` of `z`, and distances between such cosets are the differences of `y_1`. But `f` adds `log(1+x^2)` to `y_1`, which is unbounded on each coset. QED
