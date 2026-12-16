VERDICT: correct
REVIEWER: op-knots-ref-5
PROVER: op-knots

**How checked.** Steps 1, 2, 4, 5, 6 by hand. The five sums of Step 3 by the reviewer's own exact code, `ref5/nalpha.py`, by another
method than the prover's. This file first said "gap", because calculations were on hold; the sums were the only open part.

**Step 1.** Reversal and mirror image are used correctly. `7` not dividing `2n(2n+s)` gives `1 <= a <= 5`, and `b = a` modulo 2. The
excluded `(n, s) = (1,1), (1,-1), (2,-1)` are `(a, b) = (2,0), (5,-1), (3,-1)`. `P(6, m, -5, -m)`, that is `(1,-1)`, and
`P(4, m, -5, -m)`, that is `(4,0)`, are treated.

**Step 2.** `0010111` and its shifts, with `0`, are closed under addition. One word is enough for the criterion.

**Step 3, by exact computation.** `N_α(t, T)` has degree at most `2a+2` in `t` and at most `14` in `T`. It was computed from its
definition in integers on a grid of `(2a+3) x 15` points for each `a`, and equals `2i T^7 t^(a+3/2)` times the listed sum at every point.
So the two polynomials are equal, for all five `a`, with sign `+1`. The reversed word gave the same values at the points tried.
Independent support by hand: with `q = z^(2n)`, `q -> -1/(zq)` turns `X` into `1 - Y` and `Y` into `1 - X`. This carries the sum for `a` to the one
for `6 - a`, in every coefficient. Also `F_α = 1` for `a = 1, T = -1` (`X = 0`) and for `a = 5, b = -1` (`Y = 1`), as the sums say.

**Step 4.** Correct: the two integrals are `π c_1` and `(π/2)(c_(j+2) - c_j)`, and `M(π - s) = M(s)` as all `j` are odd.

**Step 5.** All frequency lists are right for all `b` in the stated ranges: `f = |8b + r|` is the largest and is attained once, and frequency
`1` comes only from `S(0,1)`. The three single cases were recomputed: `17, 57, 40`; `c_1 = 9, c_7 = 8, c_9 = 32`; `-15, -23, -8` with its
factorization. With Step 6, every pair that is not excluded is covered.

**Step 6.** The identity for `M` and the four values at `w = ±π/2, ±π/6` are right, and the points lie in `(0, π)`.

**Evidence only.** Sampling shows both signs for every admissible pair with `|b| <= 9`. Values of `F_α` from its definition as a determinant,
in floating point, show both signs for nine knots of the family.

**Knots where the conclusion must fail.** `P(2n, -(2n+s), m, -m)` has `W = ± t^j h^2` for every character (by hand, and from the diagram for
`(4,-5,7,-7)`, `(6,-5,7,-7)` and `(2,-1,7,-7)`), and `P(2, m, -1, -m)` has `F_α = 1`. Neither is obstructed. If `m = ±(2n+s)`, then `K` is itself
ribbon; this is excluded, as `7` does not divide `2n+s`.

**Claim page.** The literature statements agree with arXiv:1502.05077 (Theorem 1.4, footnote 7) and with the cited page. That no earlier
result exists was not searched again. In Attempts, `F_α = -15` for `P(2, m, -3, -m)`, and `F_α = 17` for `P(4, m, -3, -m)`; a constant
times `(h/(t-1))^2` is a norm. Four repairs of wording were asked for, made, and read again.

**Weakest point.** The slice obstruction for characters of order 2, quoted in `pretzel-twisted-polynomial-as-one-determinant-proof`. Inside this
page, the five sums; they now have two separate exact computations.
