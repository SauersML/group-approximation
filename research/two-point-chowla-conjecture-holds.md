---
rg: 2
id: two-point-chowla-conjecture-holds
kind: claim
title: "For each h >= 1 the sum of lambda(n) lambda(n + h) over n <= X, lambda the Liouville function, is O(X / (log X)^c) with an absolute c > 0 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Ordinary two-point correlations of multiplicative functions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf), 24 September 2026, Theorems 1.1 and 1.2.

**Statement.** Let `λ(n) = (-1)^{Ω(n)}`, where `Ω(n)` is the number of prime factors of `n` with multiplicity. There is an absolute constant `c > 0` such that for all integers `a_1, a_2 >= 1` and `b_1, b_2 >= 0` with `a_1 b_2 ≠ a_2 b_1` the sum of `λ(a_1 n + b_1) λ(a_2 n + b_2)` over `1 <= n <= X` is at most `K X / (log X)^c` in absolute value for all `X >= 3`; the constant
`K` depends on the four integers.

Theorem 1.2, without a rate: let `f_1, f_2` be multiplicative functions with values in the closed unit disc, and let at least one of them, `f`, have the property that for every fixed Dirichlet character `χ` the sum of `(1 - Re(f(p) conj(χ(p) p^{it})))/p` over the primes `p <= N`, minimized over real `t` with `|t| <= N`, tends to infinity with `N`. Then for all different `h_1, h_2 >= 0` the mean of `f_1(n + h_1) f_2(n + h_2)` over `n <= N` tends to 0.

**The question it answers.** The case of two factors in Chowla's conjecture, and the corrected conjecture of Elliott for two factors, for ordinary means. With logarithmic weights this was known (Tao); for ordinary means it was known outside a set of scales of logarithmic density zero (Tao and Teräväinen).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Chowla's conjecture for three and more factors: the theorem is about two.
