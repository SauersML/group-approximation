---
rg: 2
id: small-primes-obstruct-mutant-pretzels-for-large-n-proof
kind: route
title: On the line t = 1 the determinant is an odd function, so it changes sign as soon as it is not zero
target: small-primes-obstruct-mutant-pretzels-for-large-n
requires:
  - pretzel-twisted-polynomial-as-one-determinant
  - even-order-primes-obstruct-mutant-pretzel-sliceness
artifacts:
  - research/artifacts/op-knots/largen.py
  - research/artifacts/op-knots/largen.log
---

If `2` has even order modulo `p`, the second required claim gives the result. Let `p` be one of
`7, 23, 31, 47, 71, 73, 79, 89`. We use the notation of `pretzel-twisted-polynomial-as-one-determinant`. Reversing
the cyclic order replaces `m` by `-m`, so let `m > 0`. The mirror image of `P(2n, m, -2n+1, -m)` is
`P(2n', m, -2n'-1, -m)` with `n' = -n`, after reversing the cyclic order. So it is enough to treat
`K = P(2n, m, -2n-1, -m)` with `n` an integer of either sign and `|n|` large. Write `2n = bp + a`,
`0 < a < p-1`.

**Step 1.** Fix one prime `P` of `R` above 2 and one nonzero character that vanishes on `PV`. For each `a`
the polynomial `N_α(1, T)` in `Z[T]` is not zero. This is a finite check: `largen.py` evaluates it at one
integer `T` modulo the prime `2^61 - 1` and finds a nonzero value for each `a`. The word it uses is the
primitive idempotent of an irreducible cyclic code of even-weight words, which is such a word.

**Step 2.** By Claim 4 of the required claim, `M_α(0, ψ)` is an odd function of `ψ`, and by Step 1 it is not
identically zero. So there is `ψ_0` in `(0, π)` with `M_α(0, ψ_0)` and `M_α(0, -ψ_0)` nonzero of opposite signs.

**Step 3.** For `|b| >= 2` the numbers `θ_1 = ψ_0/|b|` and `θ_2 = (2π - ψ_0)/|b|` lie in `(0, π)`, and `bθ_1`,
`bθ_2` are `±ψ_0`, `∓ψ_0` modulo `2π`. `M_α` is continuous and `2π`-periodic in `ψ`. As `|b|` grows, `θ_1` and `θ_2`
tend to `0`, so for `|b| >= b_0(p, a)` the values `M_α(θ_i, bθ_i)` have opposite signs. By the criterion `K` is
not topologically slice. Take for `n_0(p)` a bound that works for the finitely many `a`. QED
