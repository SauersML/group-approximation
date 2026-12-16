---
rg: 2
id: cycles-help-planar-networks-by-a-constant-factor-proof
kind: route
title: "Contract the trees that hang from the places t steps further inside: as there are no short cycles, the result is a simple graph of the same family, so the excess of edges is at most a multiple of the number of places t steps further inside, and this is exponentially small"
target: cycles-help-planar-networks-by-a-constant-factor
requires: [small-separators-pretend-no-better-than-pieces]
---

Notation as in the claim; `p = d - 1 >= 2`; `|G|` is the number of places and `E(G)` the number of edges of `G`. Let `X` be in `W`, `r >= 2`, `A = A_r(X)` not empty, and `U_j` the set of the places at distance at most `j` from `A`; `n_j = |U_j|`, `f_j = E(X[U_j]) - n_j`. For `0 <= j <= r - 1` let `i = r - j`. So `i` goes from `r` down to 1.

**What we take over** from the proof of Theorem 1 of `small-separators-pretend-no-better-than-pieces`. There `X` is planar, but the proofs of the following facts do not use this. For `j <= r - 1` each place of `U_j` has exactly `d` neighbours, and each cycle in `X[U_j]` has at least `2i + 2` edges. For `1 <= j <= r - 1` the `d n_(j-1) - E(X[U_(j-1)])` edges with an end in `U_(j-1)` all lie in `X[U_j]`. So

    (1)    n_j + f_j  >=  p n_(j-1) - f_(j-1).

Let `K > 1` be such that each simple graph `H` in `W` has at most `K |H|` edges (Mader). For planar graphs we can take `K = 3`.

## 1. Contracting trees

**Lemma.** *Let `G` be in `W`, `t >= 0`, such that each cycle of `G` has more than `4t + 2` edges. Let the places of `G` be divided among `m` disjoint trees in `G`, each with a root from which its places have distance at most `t` in the tree. Then `E(G) - |G| <= (K - 1) m`.*

*Proof.* An edge of `G` that is not in the trees and has both ends in the same tree would give a cycle with at most `2t + 1` edges. Two edges between the same two trees would give a cycle with at most `4t + 2` edges. So if we contract each tree to a point, we get a simple graph `H`. It is a minor of `G`, so it is in `W`. It has `m` places and `E(G) - (|G| - m)` edges. So `E(G) - |G| + m <= K m`. QED

**First use: the places further inside.** Let `t` be a whole number with `0 <= t <= j` and `t < i/2`. Each place of `U_j` with distance `k > j - t` from `A` chooses a neighbour with distance `k - 1` from `A`. This divides `U_j` into trees whose roots are the places of `U_(j-t)`, with distances at most `t`. As `4t + 2 < 2i + 2`, the lemma gives

    (2)    f_j  <=  (K - 1) n_(j-t).

**Second use: all places.** For all `j <= r - 1`

    (3)    f_j  <=  L n_j / i,      L = 4(K - 1).

*Proof.* Let `s` be the largest whole number with `4s + 1 <= i`; so `s + 1 >= i/4`. Let `G` be a component of `X[U_j]`. Its cycles have at least `2i + 2 > 8s + 2` edges. If all places of `G` have distance at most `2s` from one place, then the lemma's first remark, for a tree of shortest ways from there, shows that `G` is a tree, and `E(G) - |G| = -1`. Otherwise let `Z` be a largest set of places of `G` with distances at least `2s + 1` between any two. Then each place of `G` has distance at most `2s` from `Z`. Let each place outside `Z` choose a neighbour that is nearer to `Z` by 1. This gives trees with the roots `Z` and with distances at most `2s`. The tree of `z` contains all places at distance at most `s` from `z`, since these are nearer to `z` than to all others in `Z`. These are at least `s + 1` places, as `G` is connected and has a place at distance more than `2s` from `z`. So there are at most `|G|/(s + 1) <= 4|G|/i` trees, and the lemma with `t = 2s` gives `E(G) - |G| <= (K - 1) 4 |G|/i`. We add over all components. QED

## 2. Theorem 2

Let `i_0` be a whole number with `i_0 >= 4L` and `i_0 >= 1`. If `r <= i_0`, the claim holds with `C = p^(i_0)`. Let `r > i_0`. We look at `j` with `i >= i_0` only.

**Rough growth.** By (3) `f_j <= n_j/4` and `f_(j-1) <= n_(j-1)/4`. So (1) gives `(5/4) n_j >= (p - 1/4) n_(j-1) >= (7/4) n_(j-1)`, so `n_(j-1) <= (5/7) n_j`.

**Fine growth.** Let `e_j` be the smallest number `>= 0` with `f_j <= e_j n_j`. By (3) `e_j <= 1/4`. By (1)

    n_j / n_(j-1)  >=  p (1 - e_(j-1)/p) / (1 + e_j)  >=  p exp(-e_(j-1) - e_j),

since `1 - x/2 >= exp(-x)` for `0 <= x <= 1`.

*The sum of the `e_j` is bounded.* If `j >= r/3`, then `i/2 <= r/3 <= j`. So we can take for `t` the largest whole number below `i/2`, which is at least `i/2 - 1`, and (2) with the rough growth gives `e_j <= (K - 1) (5/7)^(i/2 - 1)`. The sum of this over all `i >= 1` is a finite number that depends only on `K`. If `j < r/3`, then `i > 2r/3`, and (3) gives `e_j <= 3L/(2r)`. There are at most `r/3 + 1` such `j`, so their sum is at most `L/2 + 3L/(2r) <= 2L`. So the sum of all `e_j` with `i >= i_0` is at most a number `M` that depends only on `K`.

**End.** We multiply over `j = 1, ..., r - i_0` and get `|X| >= n_(r - i_0) >= p^(r - i_0) e^(-2M) |A|`. So `C = e^(2M) p^(i_0)` is enough for this `d`.

**A constant that does not depend on `d`.** Let `1 <= j <= r`. The edges with an end in `U_(j-1)` lie in `X[U_j]`, also for `j = r`. So `K n_j >= E(X[U_j]) >= d n_(j-1) - K n_(j-1)`. If `p >= 2K`, this gives `n_j >= (p/(2K)) n_(j-1)`. We use this for the last `i_0` steps, up to `j = r`, or for all `r` steps if `r <= i_0`. So `|X| >= n_r >= p^r e^(-2M) (2K)^(-i_0) |A|`. If `p < 2K`, then `p^(i_0) <= (2K)^(i_0)`. So in all cases `C = e^(2M) (2K)^(i_0)` is enough. QED

## 3. Theorem 1

Now `X` is planar. For `r = 1` there is nothing to prove. Instead of (3) we use Euler's formula, as in `small-separators-pretend-no-better-than-pieces`: `f_j <= n_j/i` for all `i >= 1`. From (1) and this bound it is shown there that, for `1 <= j <= r - 1`,

    n_j / n_(j-1)  >=  p (1 - 1/(p(i+1))) (1 - 1/(i+1))  >=  p (1 - 1/(i+1))^(1 + 1/p);

the second step holds since `1 - q/k >= (1 - 1/k)^q` for `0 < q <= 1`.

We multiply this over `t` steps up to `j`; the product of `1 - 1/k` over `k = i+1, ..., i+t` is `i/(i+t)`. For `t < i/2` this gives `n_(j-t) <= p^(-t) (3/2)^(3/2) n_j`. By (2) with `K = 3`, if also `t <= j`,

    f_j  <=  2 n_(j-t)  <=  3.68 * 2^(-t) n_j.

Let `e_j` be as above. So `e_j <= 1/i` always, and if `j >= r/3`, then also `e_j <= 3.68 * 2^(-t)` for the largest whole number `t` below `i/2`; for `i = 13, 14` this is `0.0575`, and it is halved whenever `i` grows by 2. As above

    n_(r-1) / |A|  >=  p^(r-1) * (product of 1 - e_(j-1)/2)  /  (product of 1 + e_j)      (j = 1, ..., r - 1).

*The product of `1 + e_j`.* The factors with `i <= 12` give at most `(2/1)(3/2)(4/3) ... (13/12) = 13`. For `i >= 13` and `j >= r/3` the sum of the `e_j` is at most `2 (0.0575 + 0.0288 + ...) <= 0.23`. For `i >= 13` and `j < r/3` we have `i > 2r/3` and `r >= 13`, and the sum of `1/i` over these `i` up to `r` is at most `log(r/(2r/3 - 1)) <= 0.53`. So the product is at most `13 e^(0.76) <= 27.8`.

*The product of `1 - e_(j-1)/2`.* Here `i` goes from 2 to `r`. The factors with `i <= 12` give at least the product of `1 - 1/(2k)` over `k = 2, ..., 12`, which is more than `0.322`. As `1 - x/2 >= e^(-0.52 x)` for `0 <= x <= 1/13`, the other ones give at least `e^(-0.52 * 0.76) >= 0.67`.

So `|X| >= n_(r-1) >= p^(r-1) |A| * 0.322 * 0.67/27.8 >= p^(r-1) |A|/150`.

*One more step.* As above `3 n_r >= E(X[U_r]) >= d n_(r-1) - E(X[U_(r-1)]) >= (d - 2) n_(r-1) >= (p/2) n_(r-1)`, since `f_(r-1) <= n_(r-1)`. So `|X| >= n_r >= (p/6) n_(r-1) >= p^r |A|/900`. QED
