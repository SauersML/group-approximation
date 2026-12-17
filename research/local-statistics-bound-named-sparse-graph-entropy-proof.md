---
rg: 2
id: local-statistics-bound-named-sparse-graph-entropy-proof
kind: route
title: "Ask about the pairs of vertices in random order and forget everything far away before each answer"
target: local-statistics-bound-named-sparse-graph-entropy
requires: []
---

Logarithms are to base 2 and `h(x) = -x log x - (1-x) log(1-x)`. We use

`x log(1/x) ≤ h(x) ≤ x log(e/x)`. (1)

We have `ent(G) = ent(S) + ent(E|S)`.

## 1. Names

Put the names in a uniformly random order `X_1,...,X_N`, independent of `G`. Then `ent(X_1,...,X_N) = ent(S) + log N!`, because the names are distinct. Each `X_i` has the law of `a_U`. So `ent(S) = N ent(a_U) - log N! - Δ_1`, where `Δ_1 = Σ_i ent(X_i) - ent(X_1,...,X_N) ≥ 0`.

## 2. Links

The random order and the integral over time are the method of percolative entropy (Austin and Podder, arXiv:1705.03589; Alpeev, arXiv:1705.08559).

Give each pair of vertices an independent uniform time in `[0,1]`, independent of `G`. Ask about the pairs in the order of their times. Let `H_vw` be all that is known just before the question about `vw`: the set `S`, all times, and the answers for all pairs with earlier times. Put `p_vw = P(vw in E | H_vw)`. The times are independent of `(S,E)`, so by the chain rule

`ent(E|S) = 𝔼 Σ_(pairs vw) h(p_vw)`. (2)

Let `(V,W)` be a uniformly random ordered pair of different vertices and `T` the time of this pair. Then (2) says `ent(E|S) = binom(N,2) 𝔼 h(p_VW)`.

The links with times before `T` form, apart from `VW`, a copy of `G^T` without `VW`. So `B = B_k^T(V,W)`, built from these links, is a function of `(H_VW,V,W)`. Given `T = t` its law is `ν_k^t`. Given `T = t` and `VW in E` its law is `π_k^t`. Put `p_0 = P(VW in E) = 2m/(N(N-1))`; this event is independent of `T`. By the formula of Bayes

`Q := P(VW in E | T,B) = p_0 (dπ_k^T/dν_k^T)(B)`. (3)

As `Q ≤ 1`, we have `D(π_k^t ‖ ν_k^t) ≤ log(1/p_0)`. Moreover `Q = 𝔼(p_VW | T,B)`. As `h` is concave,

`𝔼 h(p_VW) = 𝔼 h(Q) - Δ`, where `Δ = I(1_(VW in E) ; (H_VW,V,W) | T,B) ≥ 0`. (4)

By (1) and (3), changing the measure from `ν` to `π`,

`𝔼 h(Q) ≤ 𝔼 Q log(e/Q) = p_0 ∫_0^1 𝔼_(π_k^t) log(e/Q) dt = p_0 [log(e/p_0) - ∫_0^1 D(π_k^t ‖ ν_k^t) dt]`,

and the left side is at least the same expression without `e`. Multiply by `binom(N,2)`, and note `binom(N,2) p_0 = m`. With `Δ_2 = binom(N,2) Δ` this gives

`ent(E|S) = m [log(1/p_0) - ∫_0^1 D(π_k^t ‖ ν_k^t) dt] - Δ_2 + ξ`, `0 ≤ ξ ≤ m log e`. (5)

Finally `m log(1/p_0) = m log N + m log((N-1)/(2m))`, and `|m log((N-1)/(2m))| ≤ K N`, since `x |log(1/(2x))|` is bounded for `0 < x ≤ C'`.

## 3. The theorem

*Items 1 and 2.* Add section 1 and (5), and drop `Δ_1, Δ_2 ≥ 0` for the upper bound. `B_k^t` is a function of `B_(k+1)^t`, so the relative entropy does not decrease with `k`.

*Item 3.* For `k = 0`, `B` is the pair of names of `V` and `W`. If links are independent given `S`, with probabilities `p(a,b)`, then `p_VW = p(a_V,a_W)` is a function of `B`, so `Δ_2 = 0`. The assumption on `ent(S)` says `Δ_1 = o(N log N)`, and `log N! = N log N + O(N)`. ∎

## 4. The examples on the claim page

*He's first law.* A name is a fixed identity and an independent uniform string of `floor(log N)` bits, so `ent(a_U) = 2 log N + O(1)`, and `Δ_1 = O(N)`. A pair of vertices is linked with probability `O(1/N)` whatever the identities are, and the strings are independent of the links. So `dπ_0/dν_0 = O(1)` and `D(π_0 ‖ ν_0) = O(1)`. The bound is `(1 + 3/2) N log N + O(N)`.

*He's second law.* Eight of the nine matchings are fixed. For a link in one of them `dπ_0/dν_0` is `1/p_0`, the largest possible value, so its share of `m [log(1/p_0) - D]` is zero. For the ninth matching the source chooses uniformly among half of all matchings of `N/6` with `N/6` vertices. The bound is at least the entropy, and at most the bound without any information about these links. So these `N/6` links contribute `(1/6) N log N + O(N)`, and the total is `(1 + 1/6) N log N + O(N)`.

*Stars.* In the example with a common beginning the entropy is `γ log N` plus the logarithm of the number of `d`-regular graphs, `(d/2) N log N + O(N)`. In units of `log N`, a vertex with its neighbours' names has entropy at most `γ + 1 + d` and at least `γ + 1 + d - o(1)`, and the two names at a link have entropy `γ + 2 - o(1)`. The formula with stars, minus 1 for the missing order and plus `d/2` for pointing, is `(γ + 1 + d) - 1 - (d/2)(γ + 2 - 1) = d/2 + γ(1 - d/2)`.
