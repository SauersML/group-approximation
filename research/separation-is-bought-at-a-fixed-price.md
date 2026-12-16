---
rg: 2
id: separation-is-bought-at-a-fixed-price
kind: claim
title: How much separation a given error buys is governed by one number, and for the sign of the fifteen-move group this number is the square root of 3
distinct_from:
  fixed-hs-word-gap-is-linear-domination: that turns one gap into a linear inequality with some constant; this shows that the best constant fixes the whole curve between two explicit bounds, and finds it in the limit of large finite sets for one group.
  hyperlinear-radical-has-linear-word-certificate: that says for which words a linear inequality exists; this is about the best constant in it.
  central-powers-are-imitated-no-better-than-at-random: that treats matrices in which c is exactly -1; this treats every possible separation of c from 1, from 0 to 2.
  imitation-by-matrices-is-perfect-or-guessing: that asks for all elements to be kept apart at once; this asks for one fixed element only, where a better price is possible.
---

**Setting.** `|x|` is the normalized Hilbert-Schmidt norm. Let `G` be a group, `w != 1` an element and `F` a finite subset that contains `1` and `w`. We look at all maps `u` from `F` to unitary matrices of one size, any size, with `u_1 = 1`. The *error* `e(u)` is the largest `|u_g u_h - u_(gh)|` with `g, h, gh` in `F`, and the *separation* is `s(u) = |u_w - 1|`. Let

`Phi_F(x)` = supremum of `s(u)^2` over all `u` with `e(u)^2 <= x`, and `k_F(w)` = supremum of `s(u)/e(u)` over all `u` with `e(u) > 0`,

where `k_F(w)` is infinite if some `u` has `e(u) = 0` and `s(u) > 0`. We call `k_F(w)` the *price*. It can only fall when `F` grows; let `k(w)` be the infimum over all `F`. Call `w` *dead* if every homomorphism from `G` to the unitary group of a von Neumann algebra with a faithful normal trace that embeds in an ultrapower of the hyperfinite II_1 factor maps `w` to 1.

1. **One number fixes the curve.** `Phi_F` is concave, and with `k = k_F(w)`, for `0 < x <= 2`,

   `2 - 2(1 - x/2)^(k^2) <= Phi_F(x) <= k^2 x`.

   If `k` is infinite, the left side is to be read as 2. So for each finite set there are two cases only: either a separation above `sqrt(2)` can be had for every positive error, or the separation is at most `k` times the error, and `Phi_F(x)/x` tends to `k^2` for `x -> 0`. No power other than the first occurs. The second case occurs for some `F` exactly if `w` is dead.

2. **What random matrices buy in every group.** `k(w) >= sqrt(2)` for every `w != 1`. If no power `w^a` is conjugate to a power `w^b` with `a + b` odd, then `k(w) >= sqrt(3)`. This holds for every `w` of even order.

3. **An exact price.** Let `G^+` be the group with fifteen generators of `central-powers-are-imitated-no-better-than-at-random`, part 3, and `c` its central element of order 2. Then `k(c) = sqrt(3)`. In the limit of large finite sets the curve is `s = min(sqrt(3) e, 2)`: if `u` is a map from all of `G^+` to the unitary group of a tracial ultraproduct of matrix algebras, with `u_1 = 1` and all errors at most `D`, then `|u_c - 1| <= sqrt(3) D`, and for every `D <= 2/sqrt(3)` some `u` attains this.

4. **Brin's group.** Let `w` be an element of order 2 of Brin's group `2V` that fixes some point. Then `sqrt(3) <= k(w) <= 2 + sqrt(3)`.

So for the elements `c` and `w` of parts 3 and 4, and in the limit of large finite sets, nothing beats the cheapest trick by more than a factor of 2.2: take random matrices and mix them with the trivial representation.

**What is not claimed.** The linear inequality itself is older (see the pages above). Part 3 speaks of the limit of large finite sets; for a fixed list of relations the price can be much larger, and we do not have a good number. We found no name for `k(w)` in print. The neighbour is the hyperlinear profile of Slofstra and Vidick (arXiv:1711.10676v2), which keeps the separation fixed and asks for the size of the matrices.

## Attempts

- *Averages over commuting copies.* We first thought that among many commuting copies of `w` one always has separation at most the error. This is false: with the sign rule of the proof all copies can be sent to -1 at the price `sqrt(3)`.
- *Exact price for one element of `2V`.* The proof gives a conjugate of `w` with separation at most `sqrt(3)` times the error; to come back to `w` costs two more errors. We do not know whether the loss is real.
- *Older work on this.* The best constant for a fixed list of relations, with `1 - |tr|^2` in the place of squared distances, was already introduced in our notes (`notes/AGENDA.md`, on domination constants), with the fact that it is finite exactly for dead words. It was not computed for any group there.
- *Elements of odd order.* The sign rule is not available. Rules with roots of unity give prices between `sqrt(2)` and `sqrt(3)`; we did not work this out.
- *A number for a fixed list.* The 232 equations of `explicit-gap-for-linear-systems-from-2v` give a price of about `10^440`; this is an upper bound from a long chain of estimates and says little about the truth.
