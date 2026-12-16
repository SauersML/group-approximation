---
rg: 2
id: qi-shear-by-homogeneous-function-loses-cosets
kind: route
title: Take one function that is homogeneous for a dilation in which the transversal directions are very heavy; its derivatives along one line are the coefficients of a shear that is biLipschitz and tears the cosets
target: qi-kept-subgroups-contain-rank-one-directions
requires: []
---
`C` stands for constants that depend only on the group and on the choices made; they may grow from line to line. For a Lie algebra element `e` we also write `e` for the left invariant vector field, `(e F)(z) = d/dt F(z exp(te))` at `t = 0`.

## 1. The chain of a rank one direction

Let `[x,v] = xi(x) w` with `w` not 0 and a linear function `xi`, not 0. Choose `a` with `xi(a) = 1`; `p` is the kernel of `xi`.

*`p` is an ideal, and `w` commutes with `p`.* For `y` in `p`, `[[a,y],v] = [a,[y,v]] - [y,[a,v]] = -[y,w]`, and the left side is `xi([a,y]) w`. So `ad y` maps `w` to a multiple of `w`. As `ad y` is nilpotent, `[y,w] = 0` and `xi([a,y]) = 0`. So `[a,p]` lies in `p`. The centralizer `p` is a subalgebra, and `g = Ra + p`.

Put `v_0 = v`, `v_k = [a,v_(k-1)]`. *All `v_k` lie in `p` and commute with `p`:* for `k = 0` this is the definition of `p`; and for `y` in `p`, `[y,[a,v_(k-1)]] = [[y,a],v_(k-1)] + [a,[y,v_(k-1)]] = 0` by induction. Let `m >= 2` be the smallest number with `v_m = 0`. Then `v_0, ..., v_(m-1)` are linearly independent and span an abelian ideal `W` that commutes with `p`. The group acts on `W` through `Ad(p a^x) = exp(x ad a)`, for `p` in `P`, `a^x = exp(xa)`.

## 2. Choice of the direction

Let `s_0` be the Lie algebra of `S`, `v` not in `s_0`. Let `j >= 1` be the smallest number such that all `v_k` with `k >= j` lie in `s_0`. (If `j > m - 1`, this means `j = m`.) Then `v_(j-1)` is not in `s_0`. We replace `v` by `v_(j-1)` and `m` by `m - j + 1`. All statements of Section 1 remain true, except that now `m = 1` is possible; then `v` is central and lies in `[g,g]`, but the group `P` and the element `a` are the old ones. We have gained the following.

(1) For every `g` in `G`, `Ad(g)v` is in `v + s_0`, and so it is not in `s_0`.

If the original chain has `v_1, v_2, ...` in `s_0`, then `j = 1` and `v` is not changed.

## 3. The shear

Every element is uniquely `z = p a^x` with `p` in `P`. Let `s` be the class of `G`. Choose a smooth function `l : P -> [1,infinity)` with `l(p) >= d_P(1,p)/C`, whose derivative in a left invariant metric of `P` is bounded by 1 (a smoothed distance). So also `l(p) <= C (1 + d_P(1,p))`. Put

`M = m + s - 1`, `lambda(x,l) = (x^(2M) + l^2)^(1/(2M))`, `F(z) = eps x^(m-1) (lambda(x,l(p)) - lambda(x,1)) / (m-1)!`,

`b(z) = sum over 0 <= k < m of g_k(z) v_k`, `g_k = (-a)^(m-1-k) F`, `f(z) = z exp(b(z))`.

Here `(-a)^i F` is `(-1)^i` times the `i`-th derivative of `F` along the field `a`. In the coordinates `(x,p)` the field `a` is the derivative in `x` with fixed `p`.

*The derivative of `f`.* The values of `b` lie in `W`, which is abelian. So in the left invariant frame `f` maps the vector `e` at `z` to `Ad(exp(-b))e + (e b)`. For `y` in `p` this is `y + (y b)`. For `a` it is `a + [a,b] + (a b)`, since `[b,a]` lies in `W` and commutes with `b`. The coefficient of `v_k` in `[a,b] + (a b)` is `g_(k-1) + a g_k = 0` for `k >= 1`, and `a g_0 = -(-a)^m F` for `k = 0`. So

(2) `f_* a = a ± (a^m F) v_0`, `f_* y = y + sum_k (y g_k) v_k` for `y` in `p`.

*Bounds.* Give `x` the weight 1 and `l` the weight `M`. On the set of all `(x,l)` with `l > 0`, and up to its boundary except the origin, `lambda` is smooth and homogeneous of degree 1, and `lambda >= 1` on our values. So the `i`-th derivative of `x^(m-1) lambda` in `x` is bounded by `C lambda^(m-i)`, and its derivative in `l` by `C lambda^(m-i-M)`. For `i = m` the first bound, for `l(p)` and for `l = 1`, gives `|a^m F| <= C eps`. The subtracted term does not depend on `l`, so the second bound holds for `F` too.
Let `y` be in `p`. Right multiplication of `z = p a^x` by `exp(ty)` keeps `x` and multiplies `p` from the right by `exp(t Ad(a^x)y)`, and `|Ad(a^x)y| <= C (1+|x|)^(s-1) |y| <= C lambda^(s-1) |y|`. So for `0 <= i <= m-1`

`|y (a^i F)| <= C eps lambda^(m-i-M) lambda^(s-1) |y| <= C eps |y|`, since `m - i - M + s - 1 = -i <= 0`.

*Conclusion.* By (2) the derivative of `f` in the left invariant frame differs from the identity by at most `C eps`. Choose `eps` so small that this is at most 1/2. Then `f` is a local diffeomorphism, and it changes lengths of curves by factors between 1/2 and 3/2. So it is a covering map (`G` is complete), and as `G` is simply connected, it is a diffeomorphism. It is biLipschitz.

## 4. The values on a coset of P

Fix `x` and let `l -> infinity`. Then `lambda(x,l) = l^(1/M) + o(1)`, and all derivatives of `lambda` in `x` tend to 0. The subtracted term contributes to `b(z)` an element `b_x` of `W` that depends only on `x`. So `g_k` is, up to `o(1)` and up to a term that depends only on `x`, `(-1)^(m-1-k)` times the derivative of order `m-1-k` of `x^(m-1)/(m-1)!`, times `eps l^(1/M)`, that is `(-1)^(m-1) ((-x)^k/k!) eps l^(1/M)`. The sum of `((-x)^k/k!) v_k` is `exp(-x ad a) v = Ad(a^(-x)) v`. So with `tau = (-1)^(m-1) eps l(p)^(1/M)`,

(3) `f(p a^x) = p a^x exp(tau Ad(a^(-x))v + rho)`, where `rho` lies in `W` and is bounded for fixed `x`.

For `x = 0` only `g_0` is not 0, and `f(p) = p exp(±eps (l(p)^(1/M) - 1) v)`. With `m` and `v` unchanged (`j = 1`) this is the statement on the size of the loss.

*Points are moved by a sublinear amount.* Let `0 <= k <= m-1` and `i = m-1-k`. The bound for the derivative in `l`, `lambda(x,u) >= u^(1/M)` and `k+1 <= m < M` give

`|g_k| <= integral from 1 to l of C lambda(x,u)^(k+1-M) du <= integral from 1 to l of C u^((k+1)/M - 1) du <= C l^((k+1)/M)`.

If `v` was not changed in Section 2, then `m >= 2`, and `v_k` lies in the `(k+1)`-st term of the lower central series. So `|exp(g_k v_k)| <= C (1 + |g_k|^(1/(k+1))) <= C (1 + l^(1/M))` by the ball-box estimate. From `|p| <= C(1+|z|)` we get `l(p) <= C (1+|z|)^s`, since `d_P(1,exp(u)) <= C|u|` and `|u| <= C (1+|exp(u)|)^s`. So `d(z,f(z)) = |exp(b(z))| <= C (1+|z|)^(s/M)`, and `s/M = s/(m+s-1) < 1`. If `v` was changed, `v_k` lies in the `(k+2)`-nd term, and in the same way `d(z,f(z)) <= C (1 + l^((k+1)/(M(k+2))))` for the worst `k`, that is at most `C (1+|z|)^kappa` with `kappa = m/(m+1)`, since `M >= s`.

## 5. A lemma on orbits

**Lemma.** Let `A` be an abelian subalgebra of `g`, and `e_n` a sequence in `A` such that the points `exp(e_n) S` stay in a compact subset of `G/S`. Then `e_n` is bounded modulo `A ∩ s_0`.

*Proof.* Induction on the dimension of `G`. Let `z` be a central element of `g`, not 0. If `z` is in `s_0`, pass to `G/exp(Rz)`, `S/exp(Rz)` and the image of `A`; since `(A + Rz) ∩ s_0 = (A ∩ s_0) + Rz`, we get that `e_n` is bounded modulo `A ∩ ((A ∩ s_0) + Rz)`, which is `A ∩ s_0`. Let `z` be not in `s_0`. By induction, applied to `G/exp(Rz)` and the image of `S`, `e_n = e'_n + e''_n` with bounded `e'_n` in `A` and with `e''_n` in `A ∩ (s_0 + Rz)`. As `A` is abelian, `exp(e''_n) S = exp(-e'_n) exp(e_n) S` stays in a compact set. Write `e''_n = q_n + r_n z` with `q_n` in `s_0`. Then `exp(e''_n)S = exp(r_n z)S`. Coordinates of the second kind along a chain of subalgebras from `s_0` through `s_0 + Rz` to `g` identify `G/S` with a vector space in which this point has the coordinates `(r_n, 0, ..., 0)`. So `r_n` is bounded. The number `r` is a linear function on `A ∩ (s_0 + Rz)` with kernel `A ∩ s_0`. So `e''_n` is bounded modulo `A ∩ s_0`. QED

## 6. The cosets are torn

Suppose that `f(gS)` lies in the neighbourhood of radius `T` of `hS`. Choose `q` in `s_0 ∩ p`, not 0; it exists, since `exp` is injective and so `S ∩ P = exp(s_0 ∩ p)`. Let `g = p_0 a^x`. Then `g exp(tq) = p_0 exp(t Ad(a^x)q) a^x`. So by (3), for `t -> infinity`, `f(g exp(tq)) = g exp(tq) exp(tau(t) v' + rho(t))` with `v' = Ad(a^(-x))v` in `W`, bounded `rho(t)` in `W`, and

(4) `|tau(t)| -> infinity`, `tau(t) = O(t^(1/M))`, `M >= s >= 2`,

because `|exp(t q')|_P` tends to infinity for `q'` not 0 and grows at most linearly. (`G` has class at least 2, since `[g,v]` is not 0 for the original `v`.)

So `exp(-tau(t)v') exp(-tq) g^-1 h S` stays in a compact subset of `G/S`. (Here `v'` and `rho(t)` commute with `q`, and `rho(t)` is absorbed.) Let `c = g^-1 h`, and multiply by `c^-1` from the left. With `v'' = Ad(c^-1)v'` and `q'' = Ad(c^-1)q`, two commuting elements, the point `exp(-tau(t)v'' - tq'') S` stays in a compact set. By (1), `v''` is not in `s_0`. By the lemma with `A = Rv'' + Rq''`, the vector `tau(t)v'' + tq''` is bounded modulo `A ∩ s_0`.

- If `q''` is a multiple `r v''`, then `A ∩ s_0 = 0`, and `tau(t) + rt` is bounded. Here `r` is not 0, since `q''` is not 0. This contradicts (4).
- If `v''`, `q''` are independent and `A ∩ s_0 = 0`, then `t` is bounded, a contradiction.
- Otherwise `A ∩ s_0` is a line, spanned by `q'' + rv''` for some real `r`, because `v''` is not in it. Then `tau(t) - rt` is bounded. This contradicts (4), for `r = 0` and for `r` not 0.

QED

## 7. The case s = 3 by hand

Let `G` be the model filiform group of class 3, `v = Y_1`, `a = X`, so `m = 3`, `M = 5`. Write `z = exp(y) exp(xX)`, `l = (1+|y|^2)^(1/2)`, `lambda = (x^10 + l^2)^(1/10)`, `F = eps x^2 (lambda - (x^10+1)^(1/10))/2` and `b = F_xx Y_1 - F_x Y_2 + F Y_3`. In the coordinates `(x,y)` the left invariant fields are

`X = d/dx`, `Y_1 = d_1 + x d_2 + (x^2/2) d_3`, `Y_2 = d_2 + x d_3`, `Y_3 = d_3`.

*The direction X.* `X b = F_xxx Y_1 - F_xx Y_2 + F_x Y_3` and `[X,b] = F_xx Y_2 - F_x Y_3`. The sum is `F_xxx Y_1`. So `f_* X = X + F_xxx Y_1`. The function `x^2 lambda` is homogeneous of degree 3 for the weights 1 of `x` and 5 of `l`, so its third derivative in `x` has degree 0 and is bounded, for all `l >= 1`. So `|F_xxx| <= C eps`.

*The directions Y_i.* `f_* Y_i = Y_i + (Y_i F_xx) Y_1 - (Y_i F_x) Y_2 + (Y_i F) Y_3`, since the `Y_j` commute. The derivative of `lambda` in `l` is `l/(5 lambda^9)`, at most `1/(5 lambda^4)`, because `l <= lambda^5`. So the derivative of `F` in `l` is at most `eps x^2/(10 lambda^4) <= eps/(10 lambda^2)`; for `F_x` and `F_xx` the same count of degrees gives `C eps/lambda^3` and `C eps/lambda^4`. The coefficients of `Y_i` are at most `1 + |x| + x^2 <= 3 lambda^2`, and `l` has derivatives at most 1. So `|Y_i F|`, `|Y_i F_x|`, `|Y_i F_xx|` are at most `C eps`.

*The values on the sheet x = 0.* There `F = F_x = 0` and `F_xx = eps (l^(1/5) - 1)`. So `f(exp(y)) = exp(y + eps ((1+|y|^2)^(1/10) - 1) Y_1)`. On the line `exp(RY_3)`, the last term of the lower central series, the class in `G/[G,G]` is constant before `f`, and after `f` it is `eps ((1+y_3^2)^(1/10) - 1)` in the direction `Y_1`, which is unbounded. So neither the cosets of `exp(RY_3)` nor those of `[G,G]` are kept.
