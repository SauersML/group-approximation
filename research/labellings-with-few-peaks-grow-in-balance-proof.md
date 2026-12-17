---
rg: 2
id: labellings-with-few-peaks-grow-in-balance-proof
kind: route
title: "Change the weights on a set, compare the two integrals, and take a union over connected sets"
target: labellings-with-few-peaks-grow-in-balance
requires: []
---

Notation as on the claim page. Every degree is at most 4, so at most `(4e)^L` connected sets of `L` vertices contain a given vertex, and `log(4e) < 2.39`. Hence the sum of `(4e)^L e^(-4L)` over `L >= 1` is below `1/4`. For `v` in `S` we have `T_v = w_v`; otherwise `T_v = w_v + T_{p(v)}`.

**One principle.** Let `w -> w'` be a one-to-one map on a set `Omega` of weights, with Jacobian `J(w)`. Then `H(S)` is at least the integral over the image, so

    E_{Q_S} [ 1_Omega J(w) exp( sum_v (T_v(w) - T_v(w')) ) ] <= 1.                 (*)

If the map is a bijection of all weights, this is an equality.

## 1. Balance

Fix `A` and `lambda > 0`; let `w' = lambda w` on `A` and `w' = w` elsewhere. The Jacobian is `lambda^|A|`. The old tree path to `v` has new weight `T_v(w) + (lambda - 1) (weight of A on it)`, and `T_v(w')` is at most that. A vertex `a` of `A` lies on the tree paths of exactly `s_a` vertices, so

    sum_v (T_v(w') - T_v(w)) <= (lambda - 1) sum_{a in A} s_a w_a.

By (*) and Markov, `|A| log lambda - (lambda - 1) sum_A s_a w_a <= 4|A| + u` fails with probability at most `e^(-4|A| - u)`. Sum over `A`: each value of `lambda` costs at most `e^(-u)/4`. With `lambda = e^5` we get `(e^5 - 1) sum_A s_a w_a >= |A| - u`. With `lambda = 1/2` we get `sum_A s_a w_a <= 2 (4 + log 2) |A| + 2u`. QED

## 2. No cheap speed-up

The map `w -> w/(1 + kappa w)` is one-to-one on `(0, oo)` with derivative `(1 + kappa w)^(-2)`. Used on `A` it has Jacobian `exp(-D_A)`. By (*), `E exp(G_A - D_A) <= 1`. Markov and the sum over `A` as in 1. QED

## 3. Merging

Fix a path `g` from `x` to `y`, and let `w'` be `w/(1 + N w)` on `g` and `w` elsewhere. On `g` all new weights are below `1/N`. Going first along `g` and then on from `y` gives `T^x_v(w') <= T^{x,y}_v(w') + |g|/N <= T^{x,y}_v(w) + |g|/N` for all `v`. Sum over `v` and integrate over the image:

    H({x}) >= e^(-|g|) H({x,y}) E_{Q_{x,y}} exp(-D_g),   kappa = N.

Multiply by `e^(-3|g|)` and sum over all paths `g`. There are at most `4 * 3^(L-2)` of them with `L >= 2` vertices, and the sum of `4 * 3^(L-2) e^(-3L)` is below 1. The sum of `exp(-D_g - 4|g|)` is at least its largest term, `exp(-M(x,y))`. QED

## 4. Early reach

Let `v_1 = x, v_2, ...` be a tree path with `L >= c n` vertices, `T_j` the time of `v_j`, `w_j = T_j - T_(j-1)`, `T_0 = 0`, `s_j` the subtree sizes, and suppose that it ends at time at most `C n/N`. Fix a small `eta > 0`, and use item 1 with `eta n` for `u`, for `A` = the path and for all single vertices. This fails with probability at most `(N+1) e^(-eta n)`. So

    sum_j s_j w_j >= e^(-5) (c - eta) n,     s_j w_j <= 10 + 2 eta n for every j.

Put `m = eta^2 n` and suppose `F < m`. Then `s_j <= N` and `s_j T_(j-1) <= m`.
- Up to the last `j` with `T_(j-1) <= m/N`: all terms but the last add up to at most `N (m/N) = m`.
- Later `j` with `T_j > 2 T_(j-1)`: at most `log2(C/eta^2) + 1` of them.
- Other later `j`: `s_j w_j <= m w_j/T_(j-1) <= 2 m log(T_j/T_(j-1))`, together at most `2 m log(C/eta^2)`.

In all `sum_j s_j w_j = O(eta log(1/eta)) n + O(log(1/eta))`. For small `eta` this contradicts the lower bound. So `F >= eta^2 n`.

For the gain, keep the weights and allow `b` as a further source. Then `H({x,b})/H({x})` is the expectation of `exp(sum_v (T^x_v - T^{x,b}_v))`, and all `s_b` descendants of `b` gain at least `T_{p(b)}`. This is Shmalo's Lemma 2.2. Sum over `b`. QED

## 5. Growth rule

Let `H_C` be the integral of `exp(-sum_{v not in C} T_v)` over the weights outside `C`, with `C` at time 0. Given `C`, the later vertices are in uniform order among the orders in which each has an earlier neighbour. Give them independent exponential times. That `u` comes first and all works out has probability `H_{C+u}` times the integral of `e^(-(N-k)t) dt`, so `H_{C+u}/(N-k)`: after the first arrival all clocks start afresh, with `u` added to `C`. The next vertex is therefore `u` with probability `H_{C+u}/((N-k) H_C)`.

All neighbours of `u` in `C` have time 0, so `T_u = w_u`, and `w_u = 0` means that `u` belongs to `C`. For almost all weights `-d/dw_u exp(-sum T) = s_u exp(-sum T)`, and the integrand tends to 0 as `w_u` grows. Integrate over `w_u` and the other weights: `H_{C+u} = E_C[s_u] H_C`. QED

*Check.* On the path 1-2-3-4 with source 2 the next vertex is 1 with probability `1/3` and 3 with probability `2/3`, as in Example 2.1 of Burdzy and Pal, *Twin peaks*.

## 6. Cutting a long path

Let `t_0 = 2^i` be the largest power of 2 with `t_0 <= tau`. Let `t_j` be the weight of block `P_j`. Let `h_j` be the largest integer `h >= 0` with `2^h t_j <= t_0/4`, and `h_j = 0` if there is none or if the block lies in `A`. New weights: `w/(1 + kappa_0 w)` on `A` with `kappa_0 = 4|A|/t_0`; `2^(h_j) w` on `P_j` outside `A`; `w` elsewhere.

**No time grows.** Go through the vertices in the order of `T`. If `w'_v <= w_v`, use the parent of `v`, or `T_v = w_v` for a source. Otherwise `v` lies in a block with `h_j >= 1`. The vertex `c` has `T_c <= tau/4 < t_0/2`, and it and its ancestors do not lie on `P`, so `T'_c <= T_c`. From `c` one reaches `v` through `A`, whose new weight is below `t_0/4`, and then inside the block, whose new weight is at most `t_0/4`. So `T'_v < t_0 <= tau <= T_v`.

**Count.** For fixed `i`, `A`, `P`, blocks and numbers `h_j` the map is one-to-one, with Jacobian `2^(sum_j h_j |P_j - A|) e^(-D)`, where `D` is `D_A` with `kappa_0`. As `kappa_0 <= 2 kappa`, `D <= D_A + 2|A|`. Use (*) and a union: the numbers `h_j` get the weight `prod_j 2^(-h_j - 1)`, the number `i` gets a weight of order `(2 + |i|)^(-2)`, there are at most `(4e)^|A|` sets `A` of a given size, at most `|A| m 4^m` paths `P` that meet `A`, and at most `m` values of `k`. So with probability at least `1 - e^(-u)`, for all data,

    log 2 sum_j h_j (|P_j - A| - 1) <= D_A + C ( |A| + m + log m + log(2 + |log tau|) + u ).

**Gain.** Let `b = m/k`. Fewer than `2|A|/b <= k/2` blocks have more than `b/2` vertices in `A`. On the others, at least `k/2`, we have `|P_j - A| - 1 >= b/4` and `h_j >= log2(t_0/(8 t_j))`, while the `t_j` add up to at most `2 t_0`. As `log` is concave, the left side is at least `(b/4)(k/2) log(k/32) = (m/8) log(k/32)`. For `k >= k_0` this absorbs the term `C m`. QED

## 7. Winding

Let `A` consist of shortest paths between consecutive marked vertices and one to a vertex with `T <= tau/4`. It is connected and `|A| <= 5 r R`. If `m < 4|A|`, we are done. Otherwise cut `P` into blocks of about `2m/sqrt(R)` vertices, so `k` is about `sqrt(R)/2`. By assumption every block contains a marked vertex. As `m >= R`, the blocks have at least 4 vertices.

With probability `1 - O(1/n)` all weights are at most `C log n` (item 1 for single vertices, `s_v >= 1`) and `tau >= N^(-3)`. For the latter: given all other weights, the weight of a source has a decreasing density that falls at most like `e^(-N w)`, so it is at most `N`, and the weight is below `N^(-3)` with probability at most `N^(-2)`. Every `T_v` is at least the weight of a source. Hence `D_A <= C |A| log n`. Item 6 with `u = C log n`, for all starting vertices of `A`, gives `m log R <= C r R log n`. QED

## 8. One step of a peak

Lower `w_y` to `w'_y = w_y/(1 + N w_y) < 1/N` and leave the other weights. The map is one-to-one with Jacobian `(1 + N w_y)^(-2)`. A path from `y'` can be started at `y` instead, for at most `1/N` more. So `T^{x,y}_v(w') <= T^{x,y'}_v(w) + 1/N` for all `v`. Sum over `v` and integrate over the image. QED

## 9. Exact mean

Let `U = sum_v T_v`. For almost all weights `dU/dw_v = s_v`. Integrate `w_v (dU/dw_v) e^(-U)` over `w_v` by parts: the boundary terms vanish, and the integral of `e^(-U)` remains. QED

## 10. The walk

The proof of item 5 gives `H_{C+u} = E_C[s_u] H_C` for every set `C` and every neighbour `u` of `C`; connectedness was not used. Both sides of the first identity are therefore `H_{0,z,z'}`.

Each of the `N-2` vertices outside `{0,z}` lies in the subtree of exactly one neighbour of `{0,z}`. The rotation `v -> z - v` exchanges 0 and `z` and keeps the law, so the sums over the neighbours of `z` and over those of 0 are equal. Together they give `N-2` if 0 and `z` have no common neighbour and are not adjacent, and otherwise at least `N-2`, while each is at most `N-2`.

For the third point take the neighbour with the largest `E_{0,z}[s_{z'}] >= (N-2)/8`, and use `E_{0,z'}[s_z] <= N-2` in the identity.

For the last line: orders with 0 and `z` in the first two places give `H({0,z}) >= 2 F(z)/(N(N-1))`. In the other direction let `a, b` be the weights of 0 and `z`, and `U_0` the sum of the times when both are 0. Then `U >= U_0 + a + b + (N-2) min(a,b)`, and the integral of `exp(-a - b - (N-2) min(a,b))` is `2/N`. QED

## 11. Repulsion

Given that the two highest labels are the only peaks, the difference of the two places is `z` with probability proportional to `F(z)`, for `z` not next to 0. Let `pi` be the reversible measure of the walk in item 10. For a function `h` the mean of its change in one step is 0 under `pi`. Put `q = eps n`, `|k|` for the distance of `k` to 0 on the circle of length `n`, and `h(z) = u(|z_1|) + u(|z_2|)`, where `u(k) = k^2/2` for `k <= q`, then `u` rises with slope about `q` up to `n/4`, and then its slope falls linearly to 0 at `n/2`.

Let `a, a'` be the probabilities of the steps by `+e_1` and `-e_1` from `z` with `0 < z_1 < n/2`. The first coordinate changes `h` in the mean by

    (a + a')/2 (u(k+1) - 2u(k) + u(k-1)) + (a - a')/2 (u(k+1) - u(k-1)),   k = z_1.

By assumption the second part is at least 0. For `k = 0` both steps lead to `|z_1| = 1`, and the first part alone is right. The largest `k` costs at most `C q/n`. The same holds for the second coordinate and, by reflection, for negative ones. All step probabilities add up to 1. So the mean change is at least `1/2` when both `|z_1|, |z_2| < q`, and at least `-C q/n` everywhere. Hence the box has share at most `2 C q/n` under `pi`, and at most twice that under `F`. The four places next to 0, which cannot be peaks, lie in the box as well, so leaving them out changes only `C`. All `z` at distance less than `q` lie in the box. QED
