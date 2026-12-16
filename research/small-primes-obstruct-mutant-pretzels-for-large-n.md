---
rg: 2
id: small-primes-obstruct-mutant-pretzels-for-large-n
kind: claim
title: For each odd prime p < 100 dividing m but not 2n(2n±1), P(2n, m, -(2n±1), -m) is not slice once n is large
artifacts:
  - research/artifacts/op-knots/largen.py
---

For every odd prime `p < 100` there is `n_0(p)` such that for all `n >= n_0(p)`, both signs `s = ±1`, and every
odd multiple `m` of `p`: if `p` does not divide `2n(2n+s)`, then `P(2n, m, -(2n+s), -m)` is not topologically
slice. Its mutant `P(2n, -(2n+s), m, -m)` is ribbon.

- If `2` has even order modulo `p`, this is `even-order-primes-obstruct-mutant-pretzel-sliceness`, with
  `n_0 = (p+1)/2`, or `4` for `p = 5`.
- What is added are the primes with `2` of odd order: `7, 23, 31, 47, 71, 73, 79, 89`. For `p = 7`,
  `seven-obstructs-mutant-pretzel-sliceness` gives `n_0 = 3`. For the others `n_0` is not computed.

## Attempts

- **All primes.** The proof works for every odd prime `p` for which a certain polynomial `N_α(1, T)` is not
  zero, for every `0 < a < p-1`. This is checked for each prime by computer. A general proof is missing. The
  lowest coefficient in `T` does not settle it: it is a power of 2 times a minor that vanishes for `p = 7`,
  `a = 3`. A proof that `N_α(1, T)` is never zero would give the theorem for all primes `p`.
- **All `n`.** For `p = 23`, with `n = 12, 13, 14` for `s = 1` and `n = 13, 14` for `s = -1`, floating-point
  values show sign changes. No proof.
