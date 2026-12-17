---
rg: 2
id: gem-movement-at-most-m-times-mistakes
kind: claim
title: A word dies in every finite imitation of a group exactly when its length is at most a constant times the largest length of finitely many relators, for each of the five usual rulers
distinct_from:
  mf-radical-words-have-linear-certificates: "That is the operator norm case. This has one statement and one short proof for shuffles, both matrix norms, ranks over any field and all finite groups."
  padding-makes-local-hs-rigidity-global: "That passes from a linear estimate near the trivial tuple to a global one, for all generators at once. This starts from the qualitative statement and treats a single word."
  thompson-f-sofic-iff-defect-to-separation-ratio-vanishes: "That is the shuffle case for one group, with explicit constants."
---
**Setting.** `F` is the free group on `d` letters, `N` a normal subgroup, `G = F/N`, and `w` an element of `F`. A *ruler* is one of the following classes of groups with a length `l(x)`, the distance from `x` to 1.

- **Shuffles.** `Sym(X)`, `X` finite; `l` is the share of points that are moved.
- **Worst vector.** `U(n)`; `l(x)` is the operator norm of `x - 1`.
- **Average size.** `U(n)`; `l(x)^2 = tr((x-1)*(x-1))/n = 2 - 2 Re t(x)`, where `t = tr/n`.
- **Rank.** `GL_n(K)` for a fixed field `K`, or for all fields of a given class; `l(x) = rank(x-1)/n`.
- **All finite groups**, each with all its bi-invariant metrics of diameter at most 1.

An imitation of `G` is a sequence of maps `f_n` from `G` into groups of the class with `l(f_n(g) f_n(h) f_n(gh)^(-1)) -> 0` for all `g, h`. It kills `w` if `l(f_n(w)) -> 0`.

**Statement.** For each ruler the following are equivalent.

1. Every imitation of `G` kills `w`.
2. There are a finite subset `R` of `N` and a number `m` such that `l(w(s)) <= m max_(r in R) l(r(s))` for every group of the class and every `d`-tuple `s` in it.

If `N` is the normal closure of a finite set, then `R` can be taken to be that set, with another `m`: every element of `N` is a product of conjugates of its elements and their inverses.

## Proof

**2 implies 1.** Let `s` be the images of the generators under `f_n`. Then `l(r(s)) -> 0` for `r` in `R`, and `l(w(s)) - l(f_n(w)) -> 0`.

**1 implies 2.** Let `N = {r_1, r_2, ...}` and suppose that 2 fails. Then for each `n` there is a tuple `s` with `D = l(w(s)) > 0` and `l(r_i(s)) <= D/n` for `i <= n`. We replace `s` by a tuple `s'` with `l(w(s')) >= c` and `l(r_i(s')) <= 3/n` for `i <= n`, where `c > 0` depends only on the ruler. Choosing a word for every element of `G` and evaluating it at `s'` then gives an imitation that does not kill `w`, a contradiction. In each case `s -> s'` comes from a homomorphism of groups, so words may be evaluated before or after.

*Shuffles.* Let `s` act on `X^k` coordinate by coordinate, `k = ceil(1/D) <= 2/D`. An element with length `p` gets length `1 - (1-p)^k`. For `w` this is at least `1 - 1/e`, for the relators at most `kD/n <= 2/n`.

*Worst vector.* If `D > 1` keep `s`; the relators have length at most `2/n`. Otherwise take the `k`-th tensor power, `k = ceil(1/D) <= 2/D`. By telescoping, relators get length at most `kD/n <= 2/n`. Now `w(s)` has an eigenvalue `e^(ia)` with `2 sin(|a|/2) = D`, so `D <= |a| <= pi D/2` and `1 <= k|a| <= (1/D + 1) pi D/2 <= pi`. The tensor power has the eigenvalue `e^(ika)`, so its length is at least `2 sin(1/2) > 0.95`.

*Average size.* Put `u = s + 1` (direct sum with the trivial representation of the same dimension), and `v = u tensor conj(u)`. For `x` with normalized trace `t` and length `l`, the normalized trace of its image is `T = |1+t|^2/4`. From `|t| <= 1` we get `T <= (1 + Re t)/2 = 1 - l^2/4`, and `T >= ((1 + Re t)/2)^2 >= 1 - l^2/2`. Take the `k`-th tensor power of `v`, `k = ceil(1/D^2) <= 5/D^2` (as `D <= 2`). The new length satisfies `L^2 = 2 - 2T^k`. For `w` we get `T^k <= e^(-1/4)`, so `L > 0.66`. For the relators `T^k >= 1 - k D^2/(2n^2)`, so `L^2 <= 5/n^2`.

*Rank.* Split the space of `w(s)` into `A + X`, where `A` is the sum of the Jordan blocks of size 1 with eigenvalue 1, and `X` is the rest: the larger blocks with eigenvalue 1 and the part on which `w(s) - 1` is invertible. (This works over every field.) A block of size `a >= 2` with eigenvalue 1 gives rank `a - 1 >= a/2`. So if `x` is the share of `X`, then `x/2 <= D <= x`, and `w(s) - 1` has rank at least `dim X/2` on `X`. If `x > 1/2` keep `s`: then `D > 1/4`. Otherwise take the `k`-th tensor power, `k = ceil(1/x) <= 2/x`. By telescoping, relators get length at most `k D/n <= (2/x)(x/n) = 2/n`. The tensor power is the direct sum of the products of `k` factors `A` or `X`. On those with exactly one factor `X` the element `w` acts on that factor only. Their share is `k x (1-x)^(k-1) >= (1-x)^(1/x) >= 1/4` for `x <= 1/2`, so `w` gets length at least `1/8`.

*All finite groups.* Let `P` be the finite group that contains `s`. If `w(s)` were a product of at most `n` conjugates of the `r_i(s)^(+-1)`, `i <= n`, it would have length at most `n max_i l(r_i(s))` for every metric. So for some `s` it is not. Let `l'(x)` be the least number of such conjugates with product `x`, divided by `n` and cut off at 1 (and 1 if there is no such product). This is the length of a bi-invariant metric, `l'(w(s)) = 1` and `l'(r_i(s)) <= 1/n`. QED

## Remarks

- **What it says for shuffles.** `G` has a nontrivial element that no imitation by shuffles sees iff there are `w` outside `N`, `r_1, ..., r_k` in `N` and `m` such that, for every finite deck and all `d` shuffles of it, `w` moves at most `m` times as many cards as the worst of the `r_j`. No limits and no small numbers occur.
- **Connected maps suffice for shuffles.** With `sum_j` in place of `max_j`, the inequality holds for a finite action of `F` if it holds on every orbit, because both sides are sums over the orbits.
- **It is a frame.** It does not say for which group such an `m` exists.
- The amplification by powers is standard. Nothing is claimed about novelty.

## Status

Proof written on 17 December 2026 and checked by hand by a second AI agent of the project, who found it correct (`research-reviews/gem-movement-at-most-m-times-mistakes-proof.md`). Not checked by a human expert and not in Lean. Route: `gem-movement-at-most-m-times-mistakes-proof`.
