---
rg: 2
id: seven-obstructs-mutant-pretzel-sliceness-proof
kind: route
title: Five sparse sine sums, and one Fourier coefficient that is too large
target: seven-obstructs-mutant-pretzel-sliceness
requires:
  - pretzel-twisted-polynomial-as-one-determinant
artifacts:
  - research/artifacts/op-knots/verify7.py
  - research/artifacts/op-knots/verify7.log
---

We use the notation of `pretzel-twisted-polynomial-as-one-determinant` with `p = 7`.

**Step 1: reduction.** Reversing the cyclic order replaces `m` by `-m`, so let `m > 0`. For the lower sign, the mirror
image of `P(2n, m, -2n+1, -m)` is `P(2n', m, -2n'-1, -m)` with `n' = -n`, after reversing the cyclic order. So
it is enough to treat `P(2n, m, -2n-1, -m)` for nonzero integers `n`. Write `2n = 7b + a`. The hypothesis
says `1 <= a <= 5`, and `b = a (mod 2)`. The excluded knots are `(a, b) = (2, 0)`, `(5, -1)`, `(3, -1)`.

**Step 2: one word.** The order of 2 modulo 7 is 3, so `R/P` has 8 elements and `t` acts on it with order 7. The
seven nonzero characters that vanish on `PV` are permuted transitively by `t`, so their words are the
cyclic shifts of one word, `0010111` for one of the two primes. By the criterion it is enough that
`M = M_α(θ, bθ)` takes both signs for this one word.

**Step 3: the five sums.** From here on `s = θ/2`, not the sign in the claim. Put `S(k, r) = sin((2bk + r) s)`. An exact expansion of the `7 x 7`
determinant `N_α` over `Z[t, T]` (part 1 of `verify7.py`) gives, up to one common sign,
- `a = 1`: `16 S(4,3) + 32 S(3,3) - 8 S(3,1) + 24 S(2,3) - 8 S(2,1) + 8 S(1,3) + S(0,3) + S(0,1)`,
- `a = 2`: `-16 S(4,3) + 24 S(3,1) - 56 S(2,1) + 24 S(1,1) + S(0,3) - 7 S(0,1)`,
- `a = 3`: `-32 S(3,3) - 16 S(2,3) + 16 S(2,1) + 16 S(1,1) + S(0,3) + 17 S(0,1)`,
- `a = 4`: `16 S(4,5) + 24 S(3,5) + 56 S(2,3) + 24 S(1,1) + S(0,3) - 7 S(0,1)`,
- `a = 5`: `-16 S(4,5) - 8 S(3,5) + 32 S(3,3) + 8 S(2,3) - 24 S(2,1) + 8 S(1,-1) + S(0,3) + S(0,1)`.

So `M = sum c_j sin(js)` over odd `j >= 1`. Also `M(π - s) = M(s)`, so a sign change for `0 < s < π` gives one
for `0 < s < π/2`, that is `0 < θ < π`.

**Step 4: a test.** If `M` does not change sign on `(0, π)`, then `|c_(j+2) - c_j| <= 2 |c_1|` for all odd `j >= 1`.
Indeed `2 sin(s) M = sum c_j (cos((j-1)s) - cos((j+1)s))`. Its integral over `(0, π)` is `π c_1`, and its integral
against `cos((j+1)s)` is `(π/2)(c_(j+2) - c_j)`. The second is at most the first in absolute value.

**Step 5: `a = 1, 2, 4, 5`.** Outside the cases listed below, the term with `k = 4` has the largest frequency
`f = |8b + r|`, no other term has it, and no term with `k >= 1` has frequency `1`. So `|c_f| = 16`, `c_(f+2) = 0`, and
`|c_1|` is `1, 7, 7, 1`. As `16 > 14`, the test fails and `M` changes sign. The frequencies are
- `a = 1`, `b` odd: `|8b+3|, |6b+3|, |6b+1|, |4b+3|, |4b+1|, |2b+3|`. True for `b >= 1` and `b <= -3`.
- `a = 2`, `b` even: `|8b+3|, |6b+1|, |4b+1|, |2b+1|`. True for `b >= 2` and `b <= -2`.
- `a = 4`, `b` even: `|8b+5|, |6b+5|, |4b+3|, |2b+1|`. True for `b >= 2` and `b <= -2`.
- `a = 5`, `b` odd: `|8b+5|, |6b+5|, |6b+3|, |4b+3|, |4b+1|, |2b-1|`. True for `b >= 3` and `b <= -3`.

The other cases that are not excluded:
- `a = 4, b = 0`: `M = 17 sin s + 57 sin 3s + 40 sin 5s`, and `57 - 17 = 40 > 34`.
- `a = 5, b = 1`: `c_1 = 9`, `c_7 = 8`, `c_9 = 32`, and `32 - 8 = 24 > 18`.
- `a = 1, b = -1`: `M = -15 sin s - 23 sin 3s - 8 sin 5s = -4 sin(s) cos^2(s) (31 - 32 sin^2(s))`, which changes
  sign where `sin^2(s) = 31/32`.

**Step 6: `a = 3`, `b` odd.** Put `w = (2b+1) s`. As `-16 S(2,3) + 16 S(2,1) = -32 cos(2w) sin(s)`,

`M = 16 sin w - 32 sin 3w - 32 cos(2w) sin s + 17 sin s + sin 3s`.

- `b >= 1`. At `w = π/2`, `M = 48 + 49 sin s + sin 3s > 0`. At `w = π/6`, `M = -24 + sin s + sin 3s < 0`. Both
  values of `s` lie in `(0, π)`.
- `b <= -3`. At `w = -π/2`, `s = π/(2(2|b|-1)) <= π/10` and `M = -48 + 49 sin s + sin 3s < 0`. At `w = -π/6`,
  `M = 24 + sin s + sin 3s > 0`.

So `M` takes both signs in every case that is not excluded, and the criterion applies. QED

**What is by computer.** Only the five sums in Step 3: an exact integer expansion of a `7 x 7` determinant,
over all subsets of columns. Part 3 of `verify7.py` repeats Steps 5 and 6 for `|b| <= 60`.
