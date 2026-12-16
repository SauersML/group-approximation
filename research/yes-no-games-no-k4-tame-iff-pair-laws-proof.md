---
rg: 2
id: yes-no-games-no-k4-tame-iff-pair-laws-proof
kind: route
title: Glue triangles along all three sides in one direction; in the other, build every payment rule for pairs out of additional questions
target: yes-no-games-no-k4-tame-iff-pair-laws-copy
requires: [yes-no-games-tame-graphs-are-minor-closed, yes-no-games-without-3-sun-split-k4-are-tame]
---

For symmetries `A, B` let `c_AB = (AB + BA)/2`. It commutes with `A` and `B`, and its spectrum lies in `[-1, 1]`. We have `(AB)^n + (BA)^n = 2T_n(c_AB)` with the Chebyshev polynomial `T_n`. In the infinite dihedral group every element is a power of `AB` or conjugate to `A` or to `B`. So the joint law of `(A, B)` is given by `τ(A)`, `τ(B)` and the distribution of `c_AB`, a probability measure on `[-1, 1]`.

## 1 implies 2

By `yes-no-games-tame-graphs-are-minor-closed` it is enough to treat a block `H` without a `K_4` minor and with at least 3 vertices. Tutte's decomposition of `H` has only cycles and bonds as nodes, as in Lemma 3 of the route `yes-no-games-without-3-sun-split-k4-proof`. Cut every cycle into triangles in any way. As there, this gives a triangle tree `G` with the same vertices that contains `H`; it need not be thin.

Let `X_i` be symmetries in `(M, τ)`, for the vertices `i` of `G`. By statement 1, applied with larger and larger `k` and smaller and smaller `ε`, for each triangle of `G` there is a triple of symmetries in `R^ω` with the same three pair laws. Now glue the triangles as in Lemma 1 of that route. That lemma asks for a thin triangle tree only because it copies two pair laws of each triangle; here we have all three. Whenever a triangle is attached along an edge, both copies of the edge have the same law, and by Lemma 2 there they are conjugate by a unitary of `R^ω`. We get symmetries `X'_i` in `R^ω` with the same traces and the same pair laws on all edges of `G`. So `F(X') = F(X)` for every game on `H`, and `v_fin ≥ F(X)`.

## 2 implies 3

A sun has no `K_4` minor: its additional vertices have degree 2 with adjacent neighbours, and a triangle is left when they are removed.

## 3 implies 1

*A separating functional.* Consider all tuples `(τ(A), τ(B), τ(C), μ_AB, μ_BC, μ_CA)`, where `μ` is the distribution of `c` for the pair. Let `P` be the closure, in the weak topology of measures, of the set of tuples that come from matrices with the normalized trace. `P` is compact, and it is convex, because direct sums of matrices with rational weights are allowed. Suppose that statement 1 is false for some `(A, B, C)` in `(M, τ)`. Then its tuple is not in `P`. By the theorem of Hahn and Banach, and since polynomials are dense in `C[-1, 1]`, there are real numbers `β_A, β_B, β_C` and real polynomials `g_AB, g_BC, g_CA` such that

`Φ(A, B, C) = β_Aτ(A) + β_Bτ(B) + β_Cτ(C) + τ(g_AB(c_AB)) + τ(g_BC(c_BC)) + τ(g_CA(c_CA))`

is larger at `(A, B, C)` than its supremum over matrices, by some `3δ > 0`.

*Payment rules from additional questions.* Let `b, r, s` be real numbers, and let `W_+, W_-` be two questions with the biases `b, -b`, each with the couplings `r` to `A` and `s` to `B`. The best answers give together

`τ(|b + rA + sB|) + τ(|-b + rA + sB|) = 2 τ(max(|b|, |rA + sB|)) = 2 τ(max(|b|, (r^2 + s^2 + 2rs c_AB)^{1/2}))`,

because `|b + y| + |b - y| = 2 max(|b|, |y|)` for real numbers and `(rA + sB)^2 = r^2 + s^2 + 2rs c_AB`.

**Lemma.** *Let `𝒞` be the set of all functions `γ + ρc + Σ_w max(|b_w|, (r_w^2 + s_w^2 + 2r_ws_wc)^{1/2})` on `[-1, 1]`, with finite sums and real numbers. Every polynomial is a uniform limit of functions in `𝒞`.*

*Proof.* `𝒞` is closed under sums and under multiplication by positive numbers, and it contains all affine functions. For `P ≥ 1` and a sign, `(P ± c)^{1/2}` is in `𝒞`: take `b = 0` and `r, s` with `r^2 + s^2 = P`, `2rs = ±1`. The same holds for `max(k, (P + c)^{1/2})` with `k ≥ 0`. As `P -> ∞`, uniformly on `[-1, 1]`,

`4P^{3/2}(2P^{1/2} - (P + c)^{1/2} - (P - c)^{1/2}) -> c^2`,  `2P^{1/2}((P + c)^{1/2} - P^{1/2}) -> c`.

By the first limit `-c^2` is in the closure of `𝒞`. By the second, with `k = (P + c_0)^{1/2}`, so is `max(c_0, c)` for each `c_0` in `[-1, 1]`. Let `g` be a polynomial and `K ≥ |g''|` on `[-1, 1]`. The function `g + Kc^2/2` is convex and smooth. So it is an affine function plus the integral `∫ max(c_0, c) (g''(c_0) + K) dc_0`, and the integral is a uniform limit of finite sums with positive coefficients. Hence `g = (g + Kc^2/2) - Kc^2/2` is in the closure of `𝒞`. ∎

*The game.* Approximate each of the three polynomials up to `δ/3` by functions in `𝒞`, and let `Φ'` be `Φ` with these functions. Then `Φ'(A, B, C)` is larger than the supremum of `Φ'` over matrices, by at least `δ`. Up to a constant, `Φ'(A, B, C)` is the largest value of a yes/no game on a sun `S(m)` for given `A, B, C`: the affine parts give the couplings of the triangle, and each function `max(|b_w|, ...)` gives a pair of questions `W_+, W_-` with half of the biases and couplings. (Add questions without payment, so that all three sides have the same number.) The best answers to the additional questions lie in the algebra that `A, B, C` generate, and for matrices they are matrices. So for this game `v_inf > v_fin`, and `S(m)` is not tame. ∎
