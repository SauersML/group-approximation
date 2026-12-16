---
rg: 2
id: kazhdan-almost-commutants-repair-linearly-proof
kind: route
title: Let the heat flow run for a fixed time on the graph of V, cut at a good level, and take a graph that minimizes perimeter plus distance
target: kazhdan-almost-commutants-repair-linearly
requires: []
---

Constants `c_1, c_2, ...` depend only on `Gamma = <S | R>`. We may assume that `S` is not empty. Let `F` be the free group on `S` and `Delta = sum over s in S of (1 - s)^*(1 - s)` in the real group algebra, where `*` is the linear extension of inversion.

**1. An inequality for almost actions.** By Ozawa's theorem (Main Theorem of https://arxiv.org/abs/1312.5431, applied to the average of the point masses at `s` and `s^-1`, `s in S`; its Laplacian is `Delta/(2|S|)`) there are `k > 0` and `xi_1, ..., xi_q` in `R[Gamma]` with `Delta^2 - k Delta = sum xi_i^* xi_i`. Lift the `xi_i` to `R[F]`. The element `Theta = Delta^2 - k Delta - sum xi_i^* xi_i` of `R[F]` lies in the kernel of `R[F] -> R[Gamma]`. This kernel is spanned by the elements `a (r - 1) b` with `a, b in F`, `r in R`. So

`Theta = sum_{j=1..M} c_j a_j (r_j - 1) b_j`, a fixed finite sum.

Let `F` act on `Y = X x X` diagonally and on real functions by `(a f)(y) = f(a^-1 y)`. Call `f : Y -> [0,1]` *substochastic* if all row sums and all column sums are at most 1. Let `f` be substochastic. Let `D_r` in `Y` be the set of points moved by `r`; it is invariant under `r`. For functions `h, h' >= 0`

`|<(r - 1)h, h'>| <= sum over y in D_r of max(h(r^-1 y), h(y)) h'(y) <= sum over y in D_r of (h(y)^2 + h'(y)^2)`,

where the last step uses `max(p,q) t <= (p^2 + q^2)/2 + t^2/2` and the invariance of `D_r`. We use it for `h = b_j f` and `h' = a_j^-1 f`. These are again substochastic, since the action is diagonal. The set `D_r` is contained in the union of `B x X` and `X x B`. A substochastic function `h` satisfies `h^2 <= h`, so the sum of `h^2` over this union is at most `2|B|`. So `|<Theta f, f>| <= c_1 |B|`, and since `<xi^* xi f, f> >= 0`,

(I) `|Delta f|^2 >= k <Delta f, f> - c_1 |B|` for all substochastic `f`.

Here `|.|` is the norm in `l^2(Y)`.

**2. The heat flow.** Let `f` be substochastic and `f_t = e^(-t Delta) f`, `t >= 0`. As `Delta = 2|S| - sum (s + s^-1)`, the operator `e^(-t Delta)` is a convex combination of elements of `F`, so `f_t` is substochastic. Let `E(t) = <Delta f_t, f_t>`, the sum over `s` of `|f_t - s f_t|^2`. By (I), `E' = -2 |Delta f_t|^2 <= -2k E + 2 c_1 |B|`, so

`E(t) <= e^(-2kt) E(0) + c_1 |B| / k`.

As `|Delta g|^2 <= 4|S| <Delta g, g>`, we get `|f - f_t| <= integral_0^t |Delta f_u| du <= 2 sqrt|S| (sqrt(E(0))/k + t sqrt(c_1 |B|/k))`. Hence

`|f - f_t|^2 <= c_2 E(0) + c_3 t^2 |B|`.

**3. Halving the perimeter.** *Claim.* For every bijection `W` between subsets of `X` there is another one, `W'`, with

`P(W') <= P(W)/4 + c_4 |B|` and `|gr(W) triangle gr(W')| <= c_5 P(W) + c_6 |B|`.

Let `f` be the indicator function of `gr(W)`. It is substochastic, and `E(0) = P(W)`. Let `g = f_T`, with a time `T` that is chosen below and depends only on `Gamma = <S | R>`. For `1/2 <= z <= 3/4` let `G_z = {y : g(y) > z}`. A row or a column of `g` has at most one value greater than `1/2`, so `G_z` is the graph of a bijection `W_z` between subsets of `X`.

If `y` is in exactly one of `G_z` and `gr(W)`, then `|f(y) - g(y)| >= 1/4`. So `|G_z triangle gr(W)| <= 16 |f - g|^2`.

Let `I = [1/2, 3/4]`. The integral of `P(W_z)` over `z in I` is the sum over `s in S`, `y in Y` of the length of the part of `I` between `g(y)` and `g(s^-1 y)`. There are two kinds of pairs `(s,y)` for which this is not zero.
- One of the two values lies in `I`. At such a point `|f - g| >= 1/4`, so there are at most `2|S| * 16 |f - g|^2` such pairs. By the Cauchy--Schwarz inequality their contribution is at most `(32 |S|)^(1/2) |f - g| E(T)^(1/2)`.
- Neither value lies in `I`, and `I` lies between them. Then the difference is at least `1/4`, and the contribution `1/4` is at most 4 times its square. Together these pairs give at most `4 E(T)`.

As `I` has length `1/4`, some `z in I` satisfies `P(W_z) <= 4 (32|S|)^(1/2) |f - g| E(T)^(1/2) + 16 E(T)`. For each `eta > 0` the first term is at most `4 (32|S|)^(1/2) (eta |f - g|^2 + E(T)/(4 eta))`. By step 2, `|f - g|^2 <= c_2 P(W) + c_3 T^2 |B|` and `E(T) <= e^(-2kT) P(W) + c_1 |B|/k`. First choose `eta` so small that `4 (32|S|)^(1/2) eta c_2 <= 1/8`, then `T` so large that `(4 (32|S|)^(1/2)/(4 eta) + 16) e^(-2kT) <= 1/8`. This gives the first inequality of the claim for `W' = W_z`, and the second one follows from `|G_z triangle gr(W)| <= 16 |f - g|^2`.

**4. Minimizing.** Let `V` be a bijection between two subsets of `X` and `q = 1/(2 c_5)`. Among all bijections `W` between subsets of `X` choose one that minimizes

`J(W) = P(W) + q |gr(W) triangle gr(V)|`.

Since `J(W) <= J(V) = P(V)`, we have `|gr(W) triangle gr(V)| <= P(V)/q = 2 c_5 P(V)`. Let `W'` be as in the claim for this `W`. From `J(W) <= J(W')` and the triangle inequality

`P(W) <= P(W') + q |gr(W') triangle gr(W)| <= P(W)/4 + c_4 |B| + P(W)/2 + q c_6 |B|`.

So `P(W) <= 4 (c_4 + q c_6) |B|`. This proves 1.

**5. Long words.** Let `V` be a permutation, `W` as in 1, `u = s_m ... s_1` with letters `s_i` in `S` or inverse to one in `S`. For `x in X` let `(x_0,y_0) = (x, Vx)` and `(x_i,y_i) = s_i (x_{i-1}, y_{i-1})`, so `(x_m,y_m) = (ux, uVx)`. Suppose that `(x_0,y_0)` and `(ux, Vux)` belong to `gr(W)`, and that no step leaves `gr(W)`. Then `(ux, uVx)` and `(ux, Vux)` are in `gr(W)`, so `uVx = Vux`.
- The point `(x,Vx)` is not in `gr(W)` for at most `|gr(V) triangle gr(W)|` points `x`, and the same bound holds for `(ux, Vux)`.
- If the step `i` is the first one that leaves `gr(W)`, then `(x_{i-1},y_{i-1})` is a point of `gr(W)` whose image under `s_i` is not in `gr(W)`. There are at most `P(W)` such points, since `|gr(W) \ s_i^-1 gr(W)| <= |gr(W) triangle s gr(W)|` for the letter `s` of `S` with `s_i = s` or `s_i = s^-1`. Each of them comes from at most one `x`.

So the number of exceptions is at most `2C P(V) + m C |B|`. QED
