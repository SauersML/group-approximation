---
rg: 2
id: discovery-rate-by-weights-and-by-pieces-proof
kind: route
title: "Copies of points by weight turn weights into shares, and the distance to the nearest mistake gives the weights; for pieces of the group the norm of one function on a ball bounds the share"
target: discovery-rate-by-weights-and-by-pieces
requires: [finite-worlds-fool-nearly-all-or-exponentially-few, finite-machines-follow-every-group-but-must-forget, rigid-graphs-are-limits-iff-their-group-is-sofic]
---

Notation as in the claim. `g_u` is the permutation for the word `u`, and `A'_r(X)` is the set of the points of the world `X` that are right up to radius `r`.

## 1. Weights

**(1) implies (2).** Let `K' > K` and `c = log K' > delta`. For each `r` we have `a(r) >= e^(-delta r)`, so there is a world `X` with `|A'_r(X)| >= (1/2) e^(-delta r) |X|`. Let `j(x)` be the largest `j <= r` with `x` in `A'_j(X)`; here `A'_0(X) = X`. If `x` is right up to radius `j >= 1`, then `g_s x` and `g_s^(-1) x` are right up to radius `j - 1`. So `j` changes by at most 1 in each step. Let `p(x)` be proportional to `K'^(j(x))`. The points with `j(x) = r` have together at least the weight `(1/2) e^(-delta r) K'^r |X|` (before normalizing), and the points with `j(x) < n` at most `K'^n |X|`. The quotient of the second and the first number is at most `2 K'^n e^(-(c - delta) r)`, which tends to 0 for `r -> infinity`.

**(2) implies (1).** Let `r >= 1`, `K' > K`, `eps > 0`, and `X`, `p` as in (2) with `n = r`. For a large number `M` let `Z` be the set of all `(x, i)` with `x` in `X` and `1 <= i <= M p(x)`. Send `(x, i)` to `(g_s x, i)` if this is in `Z`. This partial map is one-to-one. Extend it to a permutation of `Z` in any way. Let `x` be in `A'_r(X)` and `i <= M K'^(-r) p(x)`. For each word `u` of at most `r` letters and inverse letters `p(g_u x) >= K'^(-r) p(x)`, so `(g_u x, i)` is in `Z`. So the words `u` move `(x, i)` as they move `x`, and `(x, i)` is right up to radius `r`. The share of these points is at least `(sum over A'_r(X) of (M K'^(-r) p(x) - 1))/M`, which tends to at least `(1 - eps) K'^(-r)` for `M -> infinity`. So `a(r) >= (1 - eps) K'^(-r)` for all `eps > 0`, `K' > K` and `r`, and `delta <= log K`. QED

## 2. Pieces

**Upper bounds for the rates.** For balls `P = B_m` the set `int_r P` contains `B_(m-r)`. If `|B_(m-r)|/|B_m| <= q < e^(-v r)` for all `m >= r`, then `B_m` would grow faster than at the rate `v`. So `a_P(r) >= e^(-v r)`. 

`F_P <= l delta_P`: let `y > 0`, and let `r` be the least whole number above `(l + y) t`. As `|[s_j] ... [s_1]|/j -> l` almost surely, for large `t` all `[s_j] ... [s_1]` with `j <= t` have length at most `r` with probability at least `1 - eps`. So for `x` in `int_r P` the walk stays in `P` with probability at least `1 - eps`, and `b_P(t) >= a_P(r) >= e^(-delta_P r)`. The last step is Fekete's lemma: `int_(r+t) P` lies in `int_t (int_r P)`, so `a_P(r+t) <= a_P(r) a_P(t)`.

`F_P <= h`: let `y > 0`, and let `mu_j` be the law of `y_j = [s_j] ... [s_1]`. As `-(1/j) log mu_j(y_j) -> h` almost surely (Kaimanovich and Vershik; Derriennic), for large `t` we have with probability near 1 for all `j` with `t <= j <= 2t`: `e^(-(h+y) j) <= mu_j(y_j) <= e^(-(h-y) j)`. Let `P` be the set of all `g` with `mu_j(g) >= e^(-(h+y) j)` for some `j` between `t` and `2t`. So `|P| <= (t+1) e^(2 (h+y) t)`. Let `Q` be the set of the `x` in `P` from which the walk stays in `P` for the time `t` with probability at least `1 - eps`. As `y_t, ..., y_(2t)` are all in `P` with probability near 1, `y_t` is in `Q` with probability at least 1/2 for large `t`, and also `mu_t(y_t) <= e^(-(h-y) t)`. So `|Q| >= (1/4) e^((h-y) t)`, and `|Q|/|P| >= e^(-(h + 3y) t)/(4(t+1))`. QED

**Lower bounds with rapid decay.** Let `|| lambda(f) || <= C (1 + r)^C ||f||_2` for all functions `f` on `B_r`, where `lambda` is the regular representation. Let `Q`, `P` be finite sets in `G`, and `f >= 0` a function on `B_r` such that for each `x` in `Q` the sum of `f(g)` over the `g` with `gx` in `P` is at least `c > 0`. Then

    c |Q|  <=  sum over x in Q, g of f(g) 1_P(gx)  =  < lambda(f) 1_Q , 1_P >  <=  || lambda(f) || (|Q| |P|)^(1/2),

    (1)   |Q| / |P|  <=  || lambda(f) ||^2 / c^2  <=  C^2 (1+r)^(2C) ||f||_2^2 / c^2.

*The careful rate.* Let `Q = int_r P`, `f = 1/|B_r|` on `B_r`, `c = 1`. As `|B_r| >= e^(v r)`, we get `a_P(r) <= C^2 (1+r)^(2C) e^(-v r)`. So `delta_P = v`.

*The random walker.* Let `Q` be the set of the `x` in `P` from which the walk stays in `P` for the time `t` with probability at least `1 - eps`. Let `y > 0` and `f = mu_t` on the set of the `g` with `mu_t(g) <= e^(-(h-y) t)`, and `f = 0` elsewhere. The sum of `f` tends to 1 for `t -> infinity`, and `||f||_2^2 <= e^(-(h-y) t)`. So (1) holds with `c = (1-eps)/2` and with `r = t max |[s]|`. So `b_P(t) <= C_2 (1+t)^(C_1) e^(-(h-y) t)` for large `t`, and the lower limit of `- log b_P(t)/t` is at least `h`. QED

**Zero.** `delta_P = 0` exactly for amenable groups: if `G` is amenable, `a_P = 1` by Folner sets; if not, `a_P(r) < 1` for some `r`, and `a_P` is submultiplicative. If `G` is amenable, then `F_P = 0`. If not, `F_P > 0`: the spectral radius of `lambda(mu)` is below 1 (Section 1 of `finite-machines-follow-every-group-but-must-forget-proof`), so `|| lambda(mu_t) ||` falls exponentially, and with it `|Q|/|P|` in (1) with `f = mu_t` and `c = 1 - eps`. QED

## 3. Weighted graphs

Let `(X_i, p_i)` be `K`-weighted finite graphs that converge to a free action of `G` that preserves the measure; here the root of `X_i` is drawn with the law `p_i`. In Elek's definition the edges of the limit carry the densities, here 1, and the orbit graph is the Cayley graph of `G` with `S`. So for each `r` and `eps > 0` and all large `i` the following holds with `p_i`-probability at least `1 - eps` for `x` in `X_i`: the ball of radius `r + 1` around `x` is isomorphic to the one in the Cayley graph, and `p_i(y) >= (1 - eps) p_i(x)` for all `y` in it. For a large `M` take the points `(x, j)` with `1 <= j <= M p_i(x)`, and join `(x, j)` with `(y, j)` if `x` and `y` are joined. If `x` is as above and `j <= (1 - eps) M p_i(x)`, then the ball of radius `r` around `(x, j)` is a copy of the one around `x`. The share of these points tends to at least `(1 - eps)^2` for `M -> infinity`. So the Cayley graph is a limit of finite graphs, against the choice of `S`. QED
