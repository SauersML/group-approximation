---
rg: 2
id: rings-and-sheets-glued-at-random-converge-strongly-proof
kind: route
title: "Cut the large tori into small squares and close these up: finitely many positions of the cuts are enough for all functions, and the cut network is a random free action of finite groups"
target: rings-and-sheets-glued-at-random-converge-strongly
requires: [free-actions-of-free-products-strongly-converge]
---

**Letters.** For finite `G_i` the letters are all elements except 1, for `G_i = Z^d` the vectors `e_a` and `-e_a`. Let `D` be the number of all letters, and `d` the sum of the `d_i`. Fix `z = sum c_w w` in `C[L]`, where each `w` is a word of at most `l` letters. Let `c = sum |c_w|`, and let `W` be the number of words of at most `l` letters.

For `k >= 3` let `Q_i = G_i` if `G_i` is finite, and `Q_i = (Z/k)^(d_i)` otherwise. Let `L_k = Q_1 * ... * Q_m`, a quotient of `L`. The letters and `z` act on each `L_k`-set.

## The comparison

Let the letters act by permutations on two sets `X` and `X'`, and let `j: X -> X'` be injective. A point `y` of `X` is *bad* if `j(sy)` is not `s j(y)` for some letter `s`. For `f` in `l^2(X)` let `B` be the set of all `x` from which a word of at most `l` letters leads to a bad point (`x` itself included, if it is bad), and let `b` be the norm of `f` restricted to `B`.

1. `|z f| <= |z|_{l^2(X')} |f| + c b`.
2. If `X` and `X'` are finite and `f` has sum 0, then `|z f| <= |z|_{X'} |f| + 2 c b`.

*Proof.* Let `f'` be `f` outside `B` and 0 on `B`. Then `|z f - z f'| <= c b`. For `x` outside `B` no bad point is on the way, so `j(wx) = w j(x)` for all words `w` in `z`. Hence `j` carries `z f'` to `z (j f')`, and the norms of the two are equal. This gives 1. In 2 the sum of `j f'` is minus the sum of `f` over `B`, so its absolute value is at most `|B|^(1/2) b <= |X'|^(1/2) b`. So the constant part of `j f'` has norm at most `b`, and `z` maps it to a function of norm at most `c b`. On the rest `z` has norm at most `|z|_{X'}`. QED

3. *Choice.* Let finitely many such `j: X -> X'_j` be given, and let each point `y` of `X` be bad for at most a share `q` of them. Then for each `f` there is a `j` with `b^2 <= W q |f|^2`. *Proof.* From `x` at most `W` points are reached by words of at most `l` letters. So `x` is in the set `B` of at most a share `W q` of the `j`. Take the mean of `b^2` over all `j`. QED

## Step 1: `limsup |z|_{X_N} <= |z|_{L_k} + C k^(-1/2)`, in probability

Here `C` depends on `z` and on the groups, not on `k`. Fix `k`, and let `N` be so large that `r_N >= k^2`. Let `P` be the least common multiple of all `|Q_i|`, and `N'` the smallest multiple of `P` with `N' >= N`. So `N' - N < P`.

*Cuts.* Let `t` be one of the numbers `1, ..., k^2`. Cut each cycle `Z/n` that is a side of a torus, starting at `t`, into intervals of length `k`, and at the end one *rest* of length less than `k`. So each torus is cut into cubes of side `k` and rest points (those with a coordinate in a rest). Call a point *cut* by `t` if one of its coordinates is the first or last one of an interval or lies in a rest. For one coordinate this happens for at most `2(k + 1) + (k - 1) <= 4k` of the `k^2` values of `t`: as `n >= k^2`, the positions relative to `t` are `k^2` different consecutive ones. So a point is cut in the sheets of kind `i` by at most a share `4 d_i/k` of all `t`.

*New actions.* For given `t` let `Q_i = (Z/k)^(d_i)` act on each cube as on a torus of side `k`. The number of rest points is congruent to `N` modulo `k^(d_i)`, and `k^(d_i)` divides `N'`. So the rest points and the new points `N + 1, ..., N'` together can be divided into free orbits; choose this in any way that depends only on `t` and `N`, before the bijections are drawn. If `G_i = Q_i` is finite, let it act on `{1, ..., N}` as before and freely on the new points. This gives free actions of all `Q_i` on `{1, ..., N'}`. If a point is not cut by `t`, each letter moves it as before.

*New bijections.* Let `s` be a uniformly random permutation of `{1, ..., N}`. Insert the new points one after the other: for `e = N + 1` choose `u` in `{1, ..., N + 1}` uniformly; if `u = e` let `s'(e) = e`, otherwise let `s'(u) = e` and `s'(e) = s(u)`. This `s'` is uniform in `Sym(N + 1)`. Go on up to `N'`. The result is uniform in `Sym(N')`, and it is equal to `s` except at the chosen points `u` and the new points. Do this for each `s_i`, and do all this `k` times, independently for given `s_1, ..., s_m`. For `v = 1, ..., k` let `V_v` be the set of all points in `{1, ..., N}` that are chosen in the `v`-th time, for some `i`. It has at most `mP` elements. With probability tending to 1 (for `N -> infinity`) the sets `V_1, ..., V_k` are pairwise disjoint.

*The cut networks.* For each pair `(t, v)` let `X'_{t,v}` be the set `{1, ..., N'}`, where `g` in `Q_i` acts by `s_i'^(-1) g s_i'` with the new action for `t` and the bijections of the `v`-th time. All free actions of `Q_i` on `N'` points are conjugate. So for each `(t, v)` this is a system of independent uniformly random free actions of `Q_1, ..., Q_m`. By `free-actions-of-free-products-strongly-converge`, with probability tending to 1,

    |z|_{X'_{t,v}} <= |z|_{L_k} + 1/k      for all k^3 pairs (t, v).

*Bad points.* Let `j` be the inclusion of `X_N = {1, ..., N}` in `X'_{t,v}`. Let `y` be a point such that neither `y` nor any `sy`, `s` a letter, lies in `V_v`, and such that `s_i(y)` is not cut by `t`, for all `i` with infinite `G_i`. Then `y` is not bad: for a letter `g` in `G_i` the point `g s_i(y)` is the same for the old and the new action, and it is `s_i(gy)`, which is equal to `s_i'(gy)`. If the `V_v` are disjoint, each `y` is bad for at most a share `q = 4d/k + (D + 1)/k` of all pairs `(t, v)`.

By 2 and 3 we have for all functions `f` on `X_N` with sum 0: `|z f| <= (|z|_{L_k} + 1/k + 2c (W q)^(1/2)) |f|`. QED

## Step 2: `|z|_{L_k} <= |z|_L + C k^(-1/2)`

Let `f` be a function on `L_k` with finite support. A *piece* of kind `i` is an orbit `Q_i x` in `L_k`. We cut each piece of infinite kind, `G_i = Z^(d_i)`, by one number `t` in `Z/k`: all coordinates (with respect to a base point of the piece) are cut between `t` and `t + 1`. A point is cut if one of its coordinates is `t` or `t + 1`. For a point `y` let `F(y)` be the sum of `|f(x)|^2` over all pairs of a word of at most `l` letters and a point `x` which it leads to `y`. The sum of all `F(y)` is `W |f|^2`. In each piece choose `t` such that the sum of `F` over the cut points of the piece is at most `2 d_i/k` times the sum of `F` over the piece; the mean over `t` shows that this is possible. Then the sum of `F` over all points that are cut in one of their pieces is at most `(2d/k) W |f|^2`.

Now we unroll. Each piece has one point `x` that is nearest to 1, that is, `x` is the shortest element of `Q_i x` in the free product. Its points are `h x` with `h` in `Q_i`. For infinite kind let `T(h)` be the coordinates of `hx`, written as integers in the interval from `t + 1` to `t + k`, minus those of `x`, an element of `Z^(d_i)`; for finite kind let `T(h) = h`. Define `j: L_k -> L` by `j(1) = 1` and `j(hx) = T(h) j(x)`. For a reduced product `h_1 h_2 ... h_r` this gives a reduced product of the elements `T(h_1), ..., T(h_r)`, each taken in its piece, since `T(h) = 0` only for `h = 0`. As `T` is injective in each piece, `j` is injective (read the product from the right). If `y` is not cut in its piece of kind `i`, then `j(sy) = s j(y)` for the letters `s` of `G_i`. So all bad points are cut, and the number `b` of the comparison has `b^2 <= (2d/k) W |f|^2`. By 1, `|z f| <= (|z|_L + c (2dW/k)^(1/2)) |f|`. QED

## Step 3: `liminf |z|_{X_N} >= |z|_L`, in probability

Let `w = g_1 ... g_r` be a reduced product in `L`, with `g_a` not 1 in `G_{i_a}` and `i_a` different from `i_{a+1}`. Let `x_0` be a point of `X_N`, and `x_r = w x_0`, reached by applying `g_r`, then `g_(r-1)`, and so on. We reveal the values of the bijections one after the other. For large `N` the elements `g_a` have no fixed points. If the points up to now are all different, then the next step uses the value of a bijection `s_i` at a point where it has not been revealed; this value is uniform among those that are left. With probability `1 - O(1/N)` the element `g_a` moves it to a value that has not been revealed either, and then the next point is uniform among the points that are left. So with probability `1 - O(1/N)` all points on the way are different. In the same way the last point is different from any other given starting point. Use this for the elements `h'^(-1) h` with `h`, `h'` in a finite set `E` in `L`: with probability tending to 1, the points `h1` and `h2`, with `h` in `E` and the starting points 1 and 2 of `X_N`, are all different.

For `eps > 0` take `f` in `C[L]` with `|f| = 1` and `|z f| >= |z|_L - eps`. Put a copy of `f` at the starting point 1 and a copy of `-f` at the starting point 2. For a large set `E` the copies of `f` and of `z f` do not overlap. The sum is a function with sum 0 and norm `2^(1/2)`, and `z` maps it to a function of norm `2^(1/2) |z f|`. So `|z|_{X_N} >= |z|_L - eps`. QED

**The end.** By steps 1 and 2, `limsup |z|_{X_N} <= |z|_L + C k^(-1/2)` for each `k >= 3`, in probability. Let `k -> infinity` and use step 3. QED
