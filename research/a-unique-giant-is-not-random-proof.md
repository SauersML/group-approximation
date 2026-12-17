---
rg: 2
id: a-unique-giant-is-not-random-proof
kind: route
title: "The randomness of any quantity, averaged over the logarithm of time, is at most the sum of the squares of its jumps; without a second giant all jumps are small"
target: a-unique-giant-is-not-random
requires: []
---

Notation and statements are those of the claim page.

## Proof of Theorem 1

Let `p_e = 1 - e^(-t w_e)`, the probability that `e` is open at time `t`, and `D_e(G) = f(G ∪ e) - f(G \ e)`. The edges are independent, so the inequality of Efron and Stein gives

`Var f(G_t) ≤ Σ_e p_e (1-p_e) E D_e(G_t)²`.

`D_e(G_t)` does not depend on the state of `e`. So `(1-p_e) E D_e(G_t)² = E[ D_e(G_t)² ; e is closed at time t ]`. Together with `p_e ≤ t w_e` this gives

`Var f(G_t) ≤ t · E Σ_(e closed at time t) w_e ( f(G_t ∪ e) - f(G_t) )²`.

At time `t` each closed edge `e` opens at rate `w_e`, and then `f` jumps by `f(G_t ∪ e) - f(G_t)`. So the expectation on the right is the rate at which the mean of the sum of the squared jumps grows at time `t`. Divide by `t` and integrate. This is the first inequality.

Now let `f = C/n`. It does not decrease as edges open, and it lies between 0 and 1. So the sum of all its jumps is at most 1, and the sum of their squares is at most the largest jump. When two clusters are united, `C` grows by at most the size of the smaller one, which is at most `C²` just before. This is the second inequality. ∎

## Proof of Theorem 2

Write `X_n(t) = C(t)/n`. By (U) and Theorem 1, `∫_0^∞ Var X_n(t) dt/t -> 0`.

**The curve.** The functions `E X_n(t)` do not decrease in `t` and lie in `[0,1]`. So a given subsequence has a further subsequence along which they converge to a nondecreasing function `x` at all but countably many `t`, and along which also `Var X_n(t) -> 0` for almost all `t`. Let `R` be the set of all `t` with both properties; it is dense, and `X_n(t) -> x(t)` in probability for `t` in `R`. Since `X_n` and `x` are nondecreasing, the same follows for every `t` at which `x` is continuous (with the natural value there). By (A), `x(t) -> 0` as `t -> 0` and `x(t) -> 1` as `t -> ∞`.

**The times.** Let `0 < s < 1`, `τ' = sup {t in R : x(t) < s}` and `τ'' = inf {t in R : x(t) > s}`. Both are positive and finite, and `τ' ≤ τ''`. If `τ' < τ''`, then `x = s` on `R` between them. These intervals are disjoint for different `s`, so this happens for at most countably many `s`. Otherwise let `τ = τ' = τ''` and `ε > 0`. There are `t', t''` in `R` with `τ-ε < t' ≤ τ ≤ t'' < τ+ε` and `x(t') < s < x(t'')`. Since `T(s) ≤ t` means `X_n(t) ≥ s`, we get `t' < T(s) ≤ t''` with probability tending to 1. So `T(s) -> τ` in probability.

**The variance.** By (A) there is a `u`, which depends on `s` only, with `P(X_n(u) < s) ≤ 1/2` for all large `n`. The edges that open during `((k-1)u, ku]`, together with those already open, contain a copy of `G_u` that is independent of the past. So `P(T(s) > ku) ≤ 2^(-k)` for all `k`. Hence all moments of `T(s)` are bounded uniformly in `n`, and convergence in probability gives `Var T(s) -> 0`.

**The whole sequence.** Along the subsequence just found, `∫_0^1 min(1, Var T(s)) ds -> 0` by dominated convergence. Every subsequence has such a further subsequence, so the integrals tend to 0 along the whole sequence.

**Part (i).** It is enough to prove it along the subsequence found above. Choose `u` in `R` with `x(u) > 1 - ε/2`, and points `t_0 < t_1 < … < t_k = u` of `R` with `t_0 < ε` and distances less than `ε`. With probability tending to 1, `X_n(t_i)` and `x_n(t_i)` differ by at most `ε` for all `i`. For `t` in `[t_i, t_(i+1)]` this gives `X_n(t) ≤ X_n(t_(i+1)) ≤ x_n(t_(i+1)) + ε ≤ x_n(t+ε) + ε`, and `X_n(t) ≥ X_n(t_i) ≥ x_n(t_i) - ε ≥ x_n(t-ε) - ε`. For `t ≥ u` both `X_n(t)` and `x_n(t+ε)` are at least `1-ε`, with probability tending to 1. ∎

## Example 3

Let `ℓ -> ∞`, `N = ℓ`, and let `M` be the smallest whole number with `M (1-1/e)^ℓ ≥ 1`. Take a vertex `0` and `2N` complete graphs `B_1, …, B_(2N)` with `m` vertices each. Join `0` to one vertex of each `B_i` by `M` paths of `ℓ` edges that have only their ends in common. These paths have `L = 2NM(ℓ-1)` inner vertices in all. Take one more complete graph `D` with `d = L²` vertices and join it to `0` by one edge `g`. Let `m = d²`. All edges have rate 1, except that the paths to `B_i` with `i > N` have rate 1/2. So `n = 1 + 2Nm + L + d`, and `L/n`, `d/n` and `m/n` tend to 0.

*Bundles open at a sharp time.* A path to `B_i`, `i ≤ N`, is open at time `t` with probability `(1-e^(-t))^ℓ`. If `t < 1`, then with probability tending to 1 no path of these `N` bundles is open, since `NM (1-e^(-t))^ℓ -> 0`. If `t > 1`, then with probability tending to 1 each of these bundles has an open path, since `N exp(-M (1-e^(-t))^ℓ) -> 0`. For `i > N` the same holds with time 2 in place of 1. At every fixed `t > 0` all the complete graphs are connected with probability tending to 1.

*(U) holds.* A cluster without the vertex `0` lies in one `B_i` with its paths, or in `D`, or in one path. So it has at most `m + L + d` vertices. Of the two largest clusters at least one does not contain `0`. So `C²(t) ≤ m + L + d` at all times.

*(A) holds, and the curve is as stated.* With probability tending to 1 the cluster of `0` contains no vertex of any `B_i` if `t < 1`, all of `B_1, …, B_N` and nothing of the others if `1 < t < 2`, and all `B_i` if `t > 2`.

*The time `T(1/2)`.* Here `n/2 = Nm + (1+L+d)/2`. Let `1 < t < 2` and let `ζ` be the time at which `g` opens. If `ζ ≤ t`, the cluster of `0` has at least `1 + Nm + d ≥ n/2` vertices, with probability tending to 1. If `ζ > t`, it has at most `1 + Nm + L < n/2` vertices, with probability tending to 1, and the other clusters are smaller than `n/2`. So `P(T(1/2) ≤ t) -> P(ζ ≤ t) = 1 - e^(-t)` for `1 < t < 2`. ∎

## Example 4

(The idea is the reader's.) Take `ℓ ≥ 3` and `N, M, L, d, m` as in Example 3, but let the complete graphs have different sizes: `B_1, …, B_N` have `u` vertices together, and `B_(N+1), …, B_(2N)` have `2Nm - u` together, and inside each group the sizes differ by at most one. The number `n = 1 + 2Nm + L + d` does not depend on `u`. Let `u` run through all whole numbers between `2Nm/ℓ` and `(1-1/ℓ)2Nm`. Then every `B_i` has at least `2m/ℓ - 1` and at most `2m + 1` vertices. So (U), (A) and everything said about the bundles hold as before, uniformly in `u`, as `ℓ -> ∞`.

Let `3/ℓ ≤ s ≤ 1-3/ℓ`, with `ℓ` large. There is a `u` in the given range with `1 + u + L < sn ≤ 1 + u + d`, since `d > L + 1`. For this network and `1 < t < 2`: with probability near 1 the cluster of `0` has at least `1 + u + d ≥ sn` vertices if `ζ ≤ t`, and at most `1 + u + L < sn` if `ζ > t`; and all other clusters have at most `2m + 1 + L + d < sn` vertices. So `P(T(s) ≤ t)` is near `1 - e^(-t)`, and `Var T(s)` is larger than a fixed positive number.

Now take for `ℓ = 3, 4, …` one after the other all these networks, one for each `u`. This sequence has (A) and (U), and every `s` in `(0,1)` meets such a `u` for each large `ℓ`. ∎
