---
rg: 2
id: every-group-has-one-view-or-infinitely-many-proof
kind: route
title: Slide the price of one list of generators, and copy every mixture by the set of all elements that cost at most R
target: every-group-has-one-view-or-infinitely-many
requires: []
---
Let `Q` be the set of functions `l` from `G` to `[0, infinity)` such that `l/|.|_S` lies between two positive constants outside `1`, for one and hence for every finite generating set `S`. For `l, l'` in `Q` let `d(l,l') = log limsup l/l' + log limsup l'/l`, for `g` leaving every finite set. As `limsup l'/l = 1/liminf l/l'`, this is `log (limsup l/l' / liminf l/l')`. So it is finite and not negative, and it is 0 if and only if `l/l'` converges. As `limsup l/l'' <= limsup l/l' * limsup l'/l''`, the triangle inequality holds. Multiplying `l` or `l'` by a positive number does not change `d`. We write `S` for `|.|_S`, and may assume that generating sets are symmetric.

**Part 2.** Let `S`, `T` give different views and `D = d(S,T) > 0`.

*Mixtures.* For `s > 0` let `l_s(g)` be the smallest value of `i + sj` over all words that spell `g` and have `i` letters from `S` and `j` letters from `T`. We have

(1) `l_s <= l_(s') <= (s'/s) l_s` for `s <= s'`.

For large `s`, namely `s >= |t|_S` for all `t` in `T`, letters from `T` can be replaced by letters from `S` at no cost, so `l_s = |.|_S`. For small `s`, namely `s |u|_T <= 1` for all `u` in `S`, letters from `S` can be replaced by letters from `T`, so `l_s = s|.|_T`. With (1) all `l_s` lie in `Q`. Let `f(s) = d(S, l_s)`. By (1) and the triangle inequality `|f(s) - f(s')| <= d(l_s, l_(s')) <= log(s'/s)`. So `f` is continuous. It is 0 for large `s` and `D` for small `s`. So it takes every value `x` in `[0, D]`.

*Copies.* Fix `s`, let `C = max(1,s)` and `R > C`, and let `U_R` be the set of all `g` with `l_s(g) <= R`. It is finite, symmetric, and contains `S` and `T`. As `l_s(gg') <= l_s(g) + l_s(g')`, we have `l_s(g) <= R |g|_(U_R)`. Conversely, take a word for `g` with cost `l_s(g)`, and cut it from the left into pieces, each as long as possible with cost at most `R`. All pieces but the last cost more than `R - C`. So `|g|_(U_R) <= l_s(g)/(R - C) + 1`. Together

(2) `d(l_s, U_R) <= log (R/(R - C))`,

which goes to 0 as `R -> infinity`. Choose `s` with `f(s) = x` and then `R` such that (2) is below `eps`. Then `|d(S,U_R) - x| < eps`.

**Part 1.** `d(S,U)` depends only on `S` and the view of `U`. If there are two views, then by part 2 the numbers `d(S,U)` are dense in an interval of positive length. So there are infinitely many views. There are only countably many, as a countable group has only countably many finite subsets.

**Part 3.** Let `G = A x B` with `A`, `B` infinite. They are finitely generated, as quotients of `G`. Let `S_A`, `S_B` be finite symmetric generating sets of `A` and `B`, and `A_2` the ball of radius 2 in `A` for `S_A`. Let `S = S_A u S_B` and `T = A_2 u S_B`, as subsets of `A x 1` and `1 x B`. For `a` in `A` `|a|_T` is `|a|_S/2`, rounded up, and for `b` in `B` `|b|_T = |b|_S`. So `|g|_T/|g|_S` does not converge, and `S`, `T` give different views. By part 1 there are infinitely many. For the last sentence take `A = B` an infinite, finitely generated group in which every element has finite order (Golod; Grigorchuk).

**Part 4.** The number `n` is fixed. Let `U = S u A` and `N = |A|`. Cut `W_i` into at most `L_i/n` pieces with `n` letters and fewer than `n` single letters. So the element `g_i` spelled by `W_i` has `|g_i|_U <= L_i/n + n <= (K/n)|g_i|_S + n`, and `|g_i|_S >= L_i/K` goes to infinity. Suppose that `S` and `U` give the same view, `|g|_U/|g|_S -> c`. Then `c <= K/n`. Let `delta > 0`. For all `g` outside a finite set `E` we have `|g|_U <= (K/n + delta)|g|_S`. There are at most `(2N + |S| + 1)^m` elements with `|g|_U <= m`: each is a product of `m` factors from `A`, `A^(-1)`, `S` and `{1}`. So

`|B_S(r)| <= |E| + (2N + |S| + 1)^((K/n + delta) r)`,

and `h_S <= (K/n + delta) log(2N + |S| + 1)`. With `delta -> 0` we get `2N + |S| + 1 >= e^(h_S n/K)`. This contradicts the assumption on `A`. So `S` and `U` give different views, and part 1 applies.

**Part 5.** Suppose that infinitely many shortest words `W` have `2|A_n(W)| + |S| + 1 < e^(h_S n)`. Each `A_n(W)` is a subset of the finite ball `B_S(n)`. So infinitely many of these words have the same set `A_n(W) = A`. As `S` is finite, we can choose a sequence of them whose lengths go to infinity. By part 4 with `K = 1`, `G` has infinitely many views, a contradiction. QED
