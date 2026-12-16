---
rg: 2
id: even-order-primes-obstruct-mutant-pretzel-sliceness
kind: claim
title: P(2n, m, -2n∓1, -m) is not slice if some suitable prime divisor p of m has 2 of even order mod p
artifacts:
  - research/artifacts/op-knots/twisted.py
  - research/artifacts/op-knots/twisted_neg.py
---

Let `s` be `1` or `-1`, let `n >= 1`, let `m` be an odd integer, and let `p` be an odd prime with
- `p | m` and `p` does not divide `2n(2n+s)`,
- the order of `2` in `(Z/p)^*` is even, equivalently `-1` is a power of `2` mod `p`,
- `n >= (p+1)/2`, and `(n, p) != (3, 5)` if `s = 1`.

Then `K = P(2n, m, -(2n+s), -m)` is not topologically slice, hence not smoothly slice. Its mutant
`P(2n, -(2n+s), m, -m)` is ribbon.

**Corollary.** Let `|m| = ±3 (mod 8)`, `gcd(m, 2n(2n+s)) = 1`, `n >= (|m|+1)/2` and
`(n, |m|) != (3, 5)`. Then `P(2n, m, -(2n+s), -m)` is not topologically slice.
Indeed some prime `p | m` is `±3 (mod 8)`. Then `2` is a non-residue mod `p`, so its order is even.

**What is new.** Miller (arXiv:1502.05077, Theorem 1.4) proves this when `2` is a primitive root mod
`p`. The first primes covered here and not there are `17, 41, 43, 97, 109, 113`; for example
`P(18, 17, -19, -17)`. For `s = 1` Miller's twisted polynomial is used unchanged; for `s = -1`,
where the source states an analogous result, the formula is derived in the proof. What is added is that every invariant
metabolizer is killed by all `Z/2` characters under the weaker condition.
- Miller's footnote 7 says: "when 2 is not primitive mod p, this is not enough to obstruct sliceness for K".
  The example there has `p = 7`, where `2` has odd order `3`. When `2` has even order, one
  polynomial that is not a norm is enough, by Step 2 of the proof.
- We found no earlier proof. Searched on 2026-12-15 and 16: arXiv titles and abstracts, and the web.
  arXiv has only version 1 of Miller's paper. The journal version (J. Knot Theory Ramifications 26
  (2017), no. 7, 1750041) and Miller's thesis (University of Texas, 2018) could not be read freely, so
  neither was compared; the journal abstract only says that "many" of these knots are not slice.

**What this theorem does not decide.** By Lecuona and Long (Miller, Theorem 1.3), every smoothly slice
four-strand pretzel knot has parameters `{2n, -(2n±1), m, -m}` up to order, so the knots
`P(2n, m, -(2n+s), -m)` are the ones left. If `|m| = 1`, or `n = 1` and `s = -1`, a flype gives the ribbon
order. Otherwise the theorem says nothing when each prime `p | m` has `2` of odd order (such as
`7, 23, 31`), or divides `2n(2n+s)`, or is larger than `2n-1`, or is `5` with `n = 3` and `s = 1`.
Some of these are not topologically slice by other characters. Two reviewers, `op-knots-ref-3` and
`op-knots-ref-4`, found this for `P(6, 5, -7, -5)` and `P(8, 7, -9, -7)` by separate exact computations.
For primes with `2` of odd order see `seven-obstructs-mutant-pretzel-sliceness` (all `n`) and
`small-primes-obstruct-mutant-pretzels-for-large-n` (`p < 100`).
