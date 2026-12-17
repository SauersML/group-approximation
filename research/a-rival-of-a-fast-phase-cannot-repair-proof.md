---
rg: 2
id: a-rival-of-a-fast-phase-cannot-repair-proof
kind: route
title: "Holes that are repaired at some time cost no relative entropy; cut them on many scales"
target: a-rival-of-a-fast-phase-cannot-repair
requires: []
---

Setting and notation as in `a-rival-of-a-fast-phase-cannot-repair`.

**Two facts.** (a) By stationarity `mu(x_V)` is a mean, over states at the time before, of products of `|V|` factors in `[p,1]`. So changing one letter of `x_V` changes `log mu(x_V)` by at most `q`, and every letter has a conditional probability of at least `p`, given any other letters. The same holds for `nu`. (b) So `D_V(nu|mu) <= D_(V')(nu|mu) + q|V \ V'|` for `V'` in `V`, by the chain rule, and `D_V(nu|mu) <= q|V|`.

## Part 1

Let `0 < eta < 1/4`. Choose `k_0` such that the sums of `e_k` and of `(t_k + n_k)/n_(k+1)` over `k >= k_0` are at most `eta`. Then choose `m > k_0` such that the product of `1/(1+d_k)` over `k_0 <= k < m` is at most `eta`. Let `W` be an interval of length at least `n_m`. Put `V_m = W`, and write `n_m` for `|W|` from now on.

**Patterns inside patterns.** Let `k_0 <= k < m`, and let `V_(k+1)` be a union of disjoint intervals of length `n_(k+1)`. Put into each of them the longest possible block of islands of length `n_k` with holes `d_k n_k`. This leaves at most `2n_k + 1` places free in each. `S_k` is the union of the blocks, and `V_k = U_(S_k)`. With `N` islands in a block, `N n_k + (N-1) d_k n_k <= n_(k+1)`, so
`|V_k| <= |V_(k+1)| ( 1/(1+d_k) + n_k/n_(k+1) )`,
up to the rounding of the holes.

**One round.** Let `λ` be the start of the definition for `S_k`. Its relative entropy with respect to `mu`, on any set that contains `V_k`, is `D_(V_k)(nu|mu)`, by the chain rule, since the filling has the conditional law of `mu`. Let `X` be the state at time `t_k` on `S' = (S_k)^(t_k)`. Its relative entropy with respect to `mu` is at most as large (data processing; `mu` is stationary). Let `ell(x) = log( nu(x)/mu(x) )` for the words `x` on `S'`. The `mu`-mean of `exp(ell)` is 1, so the relative entropy of `X` is at least the mean of `ell(X)`. By (a) one letter changes `ell` by at most `2q`. With the coupling of the definition
`D_(V_k)(nu|mu) >= mean of ell(X) >= D_(S')(nu|mu) - 2q e_k |S_k|`.
By (b), and since `S_k` leaves at most `2n_k + 1` places and `S'` at most `2rt_k` more in each interval,
`D_(V_(k+1))(nu|mu) <= D_(V_k)(nu|mu) + 2q e_k |W| + q (2n_k + 1 + 2rt_k)|W|/n_(k+1)`.

**All rounds.** Adding up over `k_0 <= k < m`, with (b) for `V_(k_0)`,
`D_W(nu|mu) <= q|V_(k_0)| + (2q + 3q + 2rq) eta |W|`.
And `|V_(k_0)|/|W|` is at most the product of `1/(1+d_k) + n_k/n_(k+1)`. Since `d_k <= 1`, this is at most the product of `1/(1+d_k)` times the product of `1 + 2n_k/n_(k+1)`, so at most `eta exp(2 eta) <= 2 eta`. The rounding of the holes changes this by a bounded factor, since the numbers `1/n_k` are summable: `n_(k+1) >= 4n_k` for `k >= k_0`. So the upper limit of `D_W(nu|mu)/|W|`, uniformly over the place of `W`, is at most a constant times `eta`. []

## Part 2

Since `mu` is fast and `nu ≠ mu`, there are `a > 0` and for every large `n` an interval `W` of length `n` with `D_W(nu|mu) >= an`: this is part 1 of `fast-phases-on-a-line-are-far-apart-in-entropy`. It uses the speed of `mu` only, with any dependence of the constant on the test interval. So the conclusion of part 1 is false, and with it the assumption.

Suppose that the last statement fails for some `d`. Then for every `e > 0` and `n_0` there are `n >= n_0` and a time `t` such that `nu` repairs `(n,d)` in time `t` up to `e`. Choose one after the other for `k = 1, 2, ...` first `n_k >= 2^k (t_(k-1) + n_(k-1) + 1)` and then `t_k`, for `e_k = 2^(-k)` and `d_k = d`. All conditions of part 1 hold, a contradiction. []

**Remark: an explicit `e`.** Let `D_W(nu|mu) >= a|W|` for arbitrarily long `W` as above, and choose `m` with `q(1+d)^(-m) <= a/4`. Then the last statement holds with `e = a/(8qm)`. For otherwise choose `m` scales with `n_1` and all ratios `n_(k+1)/(t_k + n_k + 1)` as large as we like. Part 1 for these `m` rounds gives `D_W(nu|mu) <= (a/4 + 2qme + small)|W|`, and this is less than `a|W|`. Since `m` is of order `1/d` for small `d`, this `e` is of order `d`.

**Remark.** The coupling in the definition is one coupling on all blocks together, with the joint law `nu`. This is needed in the step from `X` to `D_(S')`, since `mu` does not make different blocks independent.
