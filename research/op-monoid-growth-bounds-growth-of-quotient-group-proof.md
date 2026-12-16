---
rg: 2
id: op-monoid-growth-bounds-growth-of-quotient-group-proof
kind: route
title: Some ball of S is moved by less than its size under n letters
target: op-monoid-growth-bounds-growth-of-quotient-group
requires: []
---

Let `B_r` be the set of elements of `S` that are products of at most `r` elements of `A`, so `|B_r| = γ_S(r)` and `|B_0| = 1`.

If `|B_{r+1}| ≥ (1 + 1/n)|B_r|` for all `0 ≤ r < R`, then `γ_S(R) ≥ (1+1/n)^R`, against the assumption. So there is `r < R` with `|B_{r+1}| − |B_r| < |B_r|/n`. Put `E = B_r`.

Let `x ∈ A`. Then `Ex ⊆ B_{r+1}`, so `|Ex ∖ E| ≤ |B_{r+1}| − |B_r| < |E|/n`. As `|Ex| = |E|`, also `|E ∖ Ex| = |Ex ∖ E| < |E|/n`. Multiplication by `x` on the right gives `|E ∖ Ex^{-1}| = |Ex ∖ E| < |E|/n`. So `|E ∖ Ey| < |E|/n` for every `y ∈ A ∪ A^{-1}`.

Let `h = y_1…y_m` with `1 ≤ m ≤ n` and `y_i ∈ A ∪ A^{-1}`, and put `h_i = y_iy_{i+1}…y_m`, `h_{m+1} = 1`. An element of `E` that is not in `Eh` lies in `Eh_{i+1} ∖ Eh_i` for some `i`, and `|Eh_{i+1} ∖ Eh_i| = |E ∖ Ey_i|`. So `|E ∖ Eh| < m|E|/n ≤ |E|`. Hence `E ∩ Eh ≠ ∅` and `h ∈ E^{-1}E`. This also holds for `h = 1`. So the ball of radius `n` in `G` is contained in `E^{-1}E`, and `γ_G(n) ≤ |E|^2 ≤ γ_S(R)^2`.

**Consequence 1.** Take `R = n^2`. By Bernoulli's inequality `(1+1/n)^{n^2} ≥ 2^n`, which gives the first sentence. Let `G` have exponential growth. As `γ_G(m+n) ≤ γ_G(m)γ_G(n)`, there is `λ > 0` with `γ_G(n) ≥ e^{λn}` for all `n ≥ 1`. Then for each `n` either `γ_S(n^2) ≥ 2^n` or `γ_S(n^2) ≥ γ_G(n)^{1/2} ≥ e^{λn/2}`. So `γ_S(n^2) ≥ e^{c'n}` with `c' = min(log 2, λ/2)`, and `γ_S(m) ≥ e^{c'⌊√m⌋}` for all `m ≥ 1`. If `log γ_S(n) = o(√n)`, then `γ_S(n^2) < 2^n` for large `n`, and `log γ_G(n) ≤ 2 log γ_S(n^2) = o(n)`.

**Consequence 2.** Let `log γ_S(R) ≤ KR^β` for all `R ≥ 1`, with `K ≥ 1`. Since `log(1+1/n) ≥ 1/(2n)`, the assumption `γ_S(R) < (1+1/n)^R` holds if `KR^β < R/(2n)`, that is `R^{1−β} > 2Kn`. Let `R` be the smallest such integer. Then `R ≤ (2Kn)^{1/(1−β)} + 1`, and `log γ_G(n) ≤ 2KR^β = O(n^{β/(1−β)})`. ∎
