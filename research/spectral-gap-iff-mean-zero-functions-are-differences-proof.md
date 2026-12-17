---
rg: 2
id: spectral-gap-iff-mean-zero-functions-are-differences-proof
kind: route
title: "Turn a function into two sets of equal measure in finitely many copies of the space"
target: spectral-gap-iff-mean-zero-functions-are-differences
requires: []
---

We show 1 => 2 => 4 => 1 and 1 => 3 => 4. The steps 2 => 4 and 3 => 4 are clear.

**The two theorems that we quote.**

- *(GMP)* Grabowski, Máthé and Pikhurko, https://arxiv.org/abs/1601.02958, Theorem 1.6 (i). Let a group act on a Polish space by Borel automorphisms that preserve a σ-finite measure `ν`, not zero on nonempty open sets. A measurable set `A` with `0 < ν(A) < ∞` is a *domain of expansion* if for every `η > 0` there is a finite set `R` of group elements with `ν(R.Y ∩ A) >= min((1 - η) ν(A), ν(Y)/η)` for all measurable `Y` in `A`. If `A` is one, and `B` is measurable with `ν(B) = ν(A)`, and finitely many translates of `A` cover `B` and the other way round, up to null sets, then `A` and `B` are equidecomposable up to null sets: `A` is the disjoint union of measurable `A_1, ..., A_k` and `B` of `γ_1 A_1, ..., γ_k A_k`. In their proof the elements `γ_j` come from a finite set that depends only on the covering elements and on the sets `R` for `A` and `B`, for one `η` that depends only on the number of covering elements.
- *(Means)* Let a countable group act ergodically on a probability space and preserve the measure. If the integral is the only invariant mean on `L^∞(X)`, then the action has a spectral gap (Rosenblatt 1981; Schmidt 1981; quoted by Boutonnet, Ioana and Salehi Golsefidy, Invent. Math. 208 (2017), Theorem 7.3).

A countable group action on a standard probability space has a model on a compact metric space with a measure of full support, up to null sets. So the topological assumptions in (GMP) do no harm.

## 1 => 2

Let `f` be integer-valued with integral 0 and `|f| <= n`. Put `m = n + 1`, `Ω = X x Z/m`, with the product `ν` of `μ` and the counting measure, and let `Γ' = Γ x Z/m` act on `Ω`.

*`Ω` is a domain of expansion.* `L^2(Ω)` is the tensor product of `L^2(X)` and `l^2(Z/m)`, so the action of `Γ'` on `Ω` has a spectral gap too. So there are a finite symmetric set `S` with `1` in `Γ'` and `λ < 1` such that the average `M` of the elements of `S` has norm at most `λ` on the functions with integral 0. Normalize `ν` to total mass 1. Let `Y` have measure `y > 0`. The function `M^k 1_Y` has integral `y` and lives on `S^k.Y`. By Cauchy and Schwarz

```text
y^2 <= ν(S^k.Y) ||M^k 1_Y||^2 <= ν(S^k.Y) (y^2 + λ^(2k) y),   so   ν(S^k.Y) >= y / (y + λ^(2k)).
```

For `y >= λ^k` this is at least `1 - λ^k`, and for `y < λ^k` it is at least `y / (2 λ^k)`. For large `k` this is what we need.

*Sets that contain `X x {0}`.* Let `A` contain `X x {0}`. Then the `m` translates of `A` by `Z/m` cover `Ω`. We show that `A` is a domain of expansion. Let `Y` be in `A`, and `R` a set for `Ω` and a small `η'`. One of the `m` sets `t A`, `t` in `Z/m`, contains at least the part `1/m` of `R.Y`. So for `R' = (Z/m) R` the set `R'.Y ∩ A` has measure at least `ν(R.Y)/m`. If `ν(R.Y) >= ν(Y)/η'`, this is at least `ν(Y)/(m η')`. Otherwise `ν(R.Y) >= (1 - η') ν(Ω)`; we may suppose that `R'` contains `R`, so `R'.Y` misses at most `η' ν(Ω) <= η' m ν(A)` of `A`. Take `η' <= η/m`. The set `R'` depends only on `η` and `m`, not on `A`.

*The two sets.* Write `f = f^+ - f^-`, and

```text
A = { (x, i) : 0 <= i <= f^+(x) },      B = { (x, i) : 0 <= i <= f^-(x) }.
```

Both contain `X x {0}`, and `ν(A) = ν(B)` because `f` has integral 0. By (GMP) there are `A_1, ..., A_k` and `γ_j = (g_j, t_j)` as above. Let `h_j(x)` be the number of `i` with `(x, i)` in `A_j`. This is an integer between 0 and `m`. The number of `i` with `(x, i)` in `γ_j A_j` is `h_j(g_j^-1 x) = (g_j.h_j)(x)`. Counting the points over `x` gives

```text
f^+ + 1 = h_1 + ... + h_k,      f^- + 1 = g_1.h_1 + ... + g_k.h_k,
so   f = (h_1 - g_1.h_1) + ... + (h_k - g_k.h_k).
```

The elements `g_j` come from a finite set that depends only on `n`. Pieces with the same `γ` can be joined, and for the same `g` the functions `h_j` can be added; their sum is at most `f^+ + 1 <= m`. So for each `n` there is a finite set `F_n` in `Γ` such that every such `f` is the sum over `g` in `F_n` of `h_g - g.h_g`, with `0 <= h_g <= n + 1`.

## 1 => 3

Let `f` be real-valued with integral 0. After scaling we may suppose `|f| <= 1`. There is an integer-valued `f_1` with integral 0 and `|2f - f_1| <= 1`: the integral of the integer part of `2f` is `-a` with `0 <= a < 1`; add 1 on a set of measure `a`. Then `|f_1| <= 3`, and `f = (f_1 + r_1)/2`, where `r_1 = 2f - f_1` has integral 0 and `|r_1| <= 1`. Go on with `r_1`. This gives `f = f_1/2 + f_2/4 + f_3/8 + ...` with integer-valued `f_k`, integral 0, `|f_k| <= 3`. By the last paragraph `f_k` is the sum over `g` in `F_3` of `h_(k,g) - g.h_(k,g)` with `0 <= h_(k,g) <= 4`. The series of `h_(k,g)/2^k` converges uniformly to a bounded function `h_g`, and `f` is the sum over `g` in `F_3` of `h_g - g.h_g`.

## 4 => 1

Let `θ` be a `Γ`-invariant mean on `L^∞(X)`: a positive linear functional with `θ(1) = 1` and `θ(g.h) = θ(h)`. It vanishes on all differences `h - g.h`. By 4, `θ(1_A) = θ(1_B)` if `μ(A) = μ(B)`. So `θ(1_A) = φ(μ(A))` for a function `φ` on `[0, 1]`. Because `μ` has no atoms, `φ(s + t) = φ(s) + φ(t)` for `s + t <= 1`. Also `φ >= 0` and `φ(1) = 1`. So `φ(t) = t`. Simple functions are dense in `L^∞(X)`, so `θ` is the integral. The action is ergodic: if `C` were invariant with `0 < μ(C) < 1`, then `h -> μ(C)^-1 ∫_C h` would be a second invariant mean. By (Means) the action has a spectral gap. QED

**Generators as the list.** For `a, b` in `Γ` and `k = b.h` we have `h - (ab).h = (h - b.h) + (k - a.k)`. For `k = -a^-1.h` we have `h - a^-1.h = k - a.k`. So a difference for a word in generators is a sum of differences for the generators, with functions that are again integer-valued and bounded. Differences for the same generator can be added.

**The homology.** `μ` has no atoms, so each number in `[0, 1]` is the measure of a set, and the integral maps the bounded integer functions onto the real numbers. Its kernel is the group of differences exactly if 2 holds.
