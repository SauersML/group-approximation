---
rg: 2
id: seven-obstructs-mutant-pretzel-sliceness
kind: claim
title: If 7 divides m but not 2n(2n±1), then P(2n, m, -(2n±1), -m) is not slice, with the possible exception of n = 1 and of P(4, m, -3, -m)
artifacts:
  - research/artifacts/op-knots/verify7.py
---

Let `s` be `1` or `-1`, `n >= 1`, and let `m` be an odd multiple of `7`, of either sign. Suppose `7` does not
divide `2n(2n+s)`, and `(n, s)` is not `(1, 1)`, `(1, -1)` or `(2, -1)`. Then `P(2n, m, -(2n+s), -m)` is not
topologically slice, hence not smoothly slice. Its mutant `P(2n, -(2n+s), m, -m)` is ribbon.

**Picture.** Four twisted bands stand side by side. A slice disk would have to follow one of two binary
codes of length 7, the even part of the Hamming code or its mirror image. The two codes give the same
determinant, and that determinant changes sign on the unit circle for every such `n`.

**What was known.**
- Knots of this kind with a further prime factor `q` of `m` that satisfies Miller's theorem
  (arXiv:1502.05077, Theorem 1.4) or `even-order-primes-obstruct-mutant-pretzel-sliceness` were already
  known not to be slice. `P(8, 7, -9, -7)` was settled by two reviewers of that page.
- We found no earlier result for the others, for example the other knots `P(2n, 7, -(2n±1), -7)`. The knot and its
  ribbon mutant have the same double branched cover and Alexander polynomial, so these do not decide it.
  Search: see that page.

**What stays open here.** `P(2n, m, -(2n+s), -m)` with `(n, s) = (1, -1)` is ribbon. For `P(2, m, -3, -m)` and
`P(4, m, -3, -m)` see Attempts.

## Attempts

- `P(2, m, -3, -m)` and `P(4, m, -3, -m)`, `7 | m`. Here the function `F_α` of
  `pretzel-twisted-polynomial-as-one-determinant` is constant for the words of the code. If the metabolizer
  has the full exponent at the prime `P` of the code and exponent `0` at `P̄`, these are the only characters to `Z/2` that vanish on it, and all
  their polynomials are norms. So this method stops here. Characters of order 4 could revive it.
