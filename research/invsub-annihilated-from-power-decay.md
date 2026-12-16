---
rg: 2
id: invsub-annihilated-from-power-decay
kind: route
title: If the powers of T decay fast enough, f(1+T) is the Taylor series of f at 1 evaluated at T, which is zero when f is flat at 1
target: invsub-annihilated-but-transitive
requires:
  - invsub-transitive-with-any-power-decay
---

**Choice of `V`.** `f` is not a polynomial, since a polynomial with `f^(k)(1) = 0` for all `k >= 0` is zero. So
`σ_n = sup_{m>=n} |c_m|` is positive for all `n`, and `σ_n = O(n^(-k))` for every `k`. Put
`ω(n) = min( exp((log n)^2), 1/(n^2 σ_n) )` for `n >= 1`. Then `ω(n)/n^k → ∞` for every `k`. Let `T` and `V = 1 + T` be as in Part 1 of the route
`invsub-growth-sharp-from-power-decay` for this `ω`. That is, with `b_k = inf_n ω(n)/n^k > 0`, `T` comes from the premise for
`a_k = (2e)^(-k) b_k`. As shown there, `T` is quasinilpotent, `V` is invertible with spectrum `{1}`, `V` and `T` have the same
invariant subspaces, and for `n >= 1`

(1) `1 + Σ_{k>=1} C(n+k-1,k) ||T^k|| <= 1 + ω(n)`,

where the left side bounds `||V^n||` and `||V^(-n)||`. Since `ω(n) <= exp((log n)^2)`, the growth statement holds for every `α > 0`.

**Annihilation.** By (1) and `C(n,k) <= C(n+k-1,k)`,
`Σ_{n>=1} |c_n| Σ_k C(n,k) ||T^k|| <= Σ_{n>=1} |c_n| (1 + 1/(n^2 σ_n)) <= Σ|c_n| + Σ 1/n^2 < ∞`.
The term `n = 0` adds `|c_0|`. So `Σ|c_n| ||V^n|| < ∞`, and the order of summation can be changed in
`f(V) = Σ_n c_n (1+T)^n = Σ_k ( Σ_n C(n,k) c_n ) T^k`. The inner sum is `f^(k)(1)/k!`, because the series of every derivative of `f`
converges absolutely on the closed disc. All these numbers are 0, so `f(V) = 0`.

**The example.** Let `f(z) = exp(-(1-z)^(-1/2))` with the principal branch. For `|z| < 1` the number `1-z` has positive real part, so
`(1-z)^(-1/2)` has argument in `(-π/4, π/4)` and `|f(z)| <= exp(-|1-z|^(-1/2)/√2)`. Each derivative of `f` of order at least 1 is `f` times a
finite sum of terms `const·(1-z)^(-q)`, `q > 0`. So `f` and every derivative are bounded on the disc and tend to 0 as `z → 1`. If `|f^(k)| <= B_k`, then
`n(n-1)...(n-k+1)|c_n| <= B_k`. This gives the decay of `c_n`, and then `f^(k)(1) = lim_{r→1} f^(k)(r) = 0` for `k >= 0`. ∎
