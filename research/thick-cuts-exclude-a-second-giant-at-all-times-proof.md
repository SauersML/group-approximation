---
rg: 2
id: thick-cuts-exclude-a-second-giant-at-all-times-proof
kind: route
title: "A fine grid of times turns uniqueness at each time into uniqueness at all times; and the weight around a giant that is not yet everything always leads to many small clusters, so it keeps growing"
target: thick-cuts-exclude-a-second-giant-at-all-times
requires: [giants-grow-without-jumps-if-cuts-are-thick, a-unique-giant-is-not-random]
---

Notation and statements are those of the claim page. Page G is `giants-grow-without-jumps-if-cuts-are-thick`, with its proof page; page U is `a-unique-giant-is-not-random`.

## Proof of (d)

Let `0 < ε ≤ 1/3`.

**Late times.** By the last bound on page G there is a `T > t_1` with `P( |C_1(T)| < (1-ε)n ) ≤ ε` for all large `n`. If `|C_1(T)| ≥ (1-ε)n`, then for all `t ≥ T` we have `|C_2(t)| ≤ εn` and `|C_1(t)| ≥ (1-ε)n`. Also `m_n(t) ≥ (1-ε)² ≥ 1-2ε`. So both quantities in (d) are at most `2ε` for `t ≥ T`.

**A grid.** By (c) of page G, every `t` in `[t_1,T]` has a neighbourhood `(t e^(-κ), t e^κ)`, with `κ` depending on `t`, on which `m_n` changes by at most `ε`, for all large `n`. Finitely many of them cover `[t_1,T]`. So there are times `t_1 = s_0 < s_1 < … < s_k = T`, which do not depend on `n`, with `m_n(s_(i+1)) - m_n(s_i) ≤ ε` for all `i` and all large `n`.

By (b), with probability tending to 1, `| |C_1(s_i)|/n - m_n(s_i) | ≤ ε` for all `i`. By (7) on page G, used with `ε/(k+1)` in place of `ε`, there is an `ℓ` such that for all large `n`, with probability at least `1-ε`, `Y_ℓ(s_i) ≤ |C_1(s_i)| + εn` for all `i`. Suppose that all this happens, and let `s_i ≤ t ≤ s_(i+1)`. Then `|C_1(s_(i+1))| ≤ |C_1(s_i)| + 3εn`. If `|C_2(t)| ≥ ℓ`, then

`|C_1(t)| + |C_2(t)| ≤ Y_ℓ(t) ≤ Y_ℓ(s_(i+1)) ≤ |C_1(s_(i+1))| + εn ≤ |C_1(s_i)| + 4εn ≤ |C_1(t)| + 4εn`.

So `|C_2(t)| ≤ max(ℓ, 4εn)`. And `|C_1(t)|/n ≤ |C_1(s_(i+1))|/n ≤ m_n(s_(i+1)) + ε ≤ m_n(s_i) + 2ε ≤ m_n(t) + 2ε`; the other direction is the same. ∎

## Proof of (e)

Let `β = min(β(η),1)`, let `A = C_1(t)` (one of the largest clusters, chosen by a fixed rule, if there are several), and let `c_e = min(1, t w_e)`. For two sets `C, C'` let `c(C,C')` be the total weight `c_e` of the edges between them. If `ηn ≤ |A| ≤ (1-η)n`, then by (E) the sum of `c(C,A)` over all clusters `C ≠ A` is at least `βn`. We show that not much of it comes from clusters `C` that are large or have a large weight around them.

*Large clusters.* By (4) on page G, the clusters `C ≠ A` with more than `R` vertices have on average at most the weight `2 E(Y_(R+1)(t) - |C_1(t)|)^+ + 2n/R` around them. By (7) this is at most `βn/16`, if `R` is large enough and then `n` is large.

*Large weight.* The proof of (4) gives `E exp( b/2 - |C_x| log 2 ) ≤ 1` for `b = c(∂C_x)`. So `E( b ; |C_x| ≤ R, b > K ) ≤ 2^R K e^(-K/2)` for `K ≥ 2`. Choose `K` so large that this is at most `β/16`. Then the clusters with at most `R` vertices and more than the weight `K` around them have on average at most the weight `βn/16` around them.

By Markov's inequality both together have more than the weight `βn/2` with probability at most 1/4. So, if the condition in (e) holds, then with probability at least 1/4 the clusters `C ≠ A` with `c(C,A) ≤ K` have `Σ c(C,A) ≥ βn/2`.

*Growth.* Given `G(t)`, the probability that an edge between such a `C` and `A` opens between `t` and `t e^κ` is at least `1 - e^(-κ c(C,A))`, because `t(e^κ - 1) w_e ≥ κ c_e`. Since `1 - e^(-κz)` is concave in `z`, this is at least `c(C,A) (1-e^(-κK))/K` for `c(C,A) ≤ K`. So on average at least `(1/4) (βn/2) (1-e^(-κK))/K` clusters are joined to `A` in this time, each with at least one vertex. This is (e) with `γ = β(1-e^(-κK))/(8K)`. ∎

## Proof of the Corollary

The first half of (13) is assumed. The second half, `E|C_1(t)|/n -> 1` for `n -> ∞` and then `t -> ∞`, is the last bound on page G.

*(17).* Let `t_1 > 0`. By (d), used with some `t_0 < t_1`, `sup_(t ≥ t_1) |C_2(t)|/n -> 0`. For `t ≤ t_1` we have `|C_2(t)| ≤ |C_1(t_1)|`, and the mean of this divided by `n` is as small as we like if `t_1` is small.

*(15).* Let `0 < s < 1`. By Theorem 2 (ii) on page U every subsequence has a further subsequence along which `|C_1(t)|/n` tends to a curve `x(t)`, and along which `Var T(s) -> 0` unless `x = s` on an interval of positive length. Suppose that there is such an interval, and choose `t < t e^κ` inside it, not at its ends, with `κ ≤ 1`. Then `x` is continuous at both times. With `η = min(s,1-s)/2`, `P( ηn ≤ |C_1(t)| ≤ (1-η)n ) -> 1`. By (e) with some `t_0 < t`, `m_n(t e^κ) ≥ m_n(t) + γ`. But both sides tend to `s`. This is a contradiction. So `Var T(s) -> 0` along the further subsequence, and therefore along the whole sequence. ∎
