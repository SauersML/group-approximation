---
rg: 2
id: long-intervals-follow-windows-with-short-delays-proof
kind: route
title: "A delay of nearly linear length is the same as almost fast forgetting"
target: long-intervals-follow-windows-with-short-delays
requires:
  - two-phases-on-a-line-are-not-both-almost-fast
---

Setting as in `long-intervals-follow-windows-with-short-delays`. We may take `0 <= beta < 1` and `B >= g/2`. Let `f(t) = (log(t+3))^beta`. It is at least 1 and does not decrease, and `t/f(t)` does not decrease.

**Step 1: `nu` is `beta`-fast** in the sense of (Fs) in `two-phases-on-a-line-are-not-both-almost-fast`. Let `B'` be an event at time 0 and `A_t` an event on an interval `J` of length `n` at time `t`. As `nu` is stationary, `nu(B' and A_t) - nu(B')nu(A_t)` is the integral of `P_t(x,A) - nu(A)` over `B'` with respect to `nu`. So its absolute value is at most `min(1, C_n exp(-gt))`. We claim that this is at most

`exp(Bn) exp( -(g/2) t/f(t) )`.

- If `gt >= 2Bn f(n)`, then `C_n exp(-gt) <= exp(Bn f(n) - gt) <= exp(-gt/2) <= exp( -(g/2) t/f(t) )`.
- If `gt < 2Bn f(n)`, put `s = (2B/g) n f(n)`. Then `t < s` and `s >= n`, so `t/f(t) <= s/f(s) <= s/f(n) = (2B/g) n`. So the exponent `Bn - (g/2) t/f(t)` is at least 0, and the bound is at least 1.

This is (Fs) with `C = 1`, `b = B` and `g/2` in place of `g`.

**Step 2.** Let `e` be in `(0,1)`. Lemma 3 of `two-phases-on-a-line-are-not-both-almost-fast-proof`, with `e/2` in place of `e`, gives numbers `T*, l, C*` and `delta > 0` that depend only on `e` and the constants. Let `t_1` be so large that `C_n exp(-g t_1) <= delta` for all `n <= l`; these are finitely many conditions. Let `x` be a start, `t >= t_0 = t_1 + T*`, and `I` an interval of length `n`. Consider the process from time `t - T*` to time `t`. At all these times the law is within `delta` of `nu` on every interval of length at most `l`. So Lemma 3 applies with `K_0 = I` and `N = 1`: the state at time `t` can be coupled with a state with the law `nu` so that on average at most `(e/2) n + C*` places of `I` have different letters. For `n >= n_0 = 2C*/e` this is at most `en`. ∎
