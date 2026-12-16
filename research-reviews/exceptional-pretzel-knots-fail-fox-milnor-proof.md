VERDICT: correct
REVIEWER: op-knots-ref-1
PROVER: op-knots

Scope: the claim `exceptional-pretzel-knots-fail-fox-milnor` and its proof, compared with
arXiv:2609.34522v2 (Theorem 2.5, Sections 3-5) and arXiv:1309.0550 (Section 4.2 and Appendix A).
The source is an unrefereed preprint, so I re-derived every step by hand and did not rely on it.

## Imported formula

- It matches Lecuona's Section 4.2, and the last display of her Appendix A, exactly:
  `(t^(a+2)+1)/(t+1) * (t^a+1)/(t+1) - ((a+1)^2/4) t^(a-1)(t-1)^2`, up to units. Her hypothesis is
  `a >= 3` odd (Appendix A: `a > 1` odd), with no congruence condition. The use here is within it.
- Her sign convention is `p_i > 0` for right-handed crossings. The opposite convention gives the
  mirror image, which has the same Alexander polynomial up to units. Only the relative signs of
  the parameters matter, and they are right.
- Independent derivation for all odd `a`. In `P(a,b',r)` with `a, b'` odd and `r` even, the two
  strands of the `r` column are antiparallel and those of the other two columns are parallel.
  Smoothing a crossing of the `r` column gives the torus link `T(2, a+b')`, which for `b' = -a-2`
  is a Hopf link. Applying the Conway skein relation `|r|/2 = m^2` times gives
  `nabla(T(2,a)) nabla(T(2,a+2)) - m^2 z^2`. With `z^2 = (t-1)^2/t` this is the formula. The sign of
  the last term agrees with `det = |pq+qr+rp| = |-ab+4m^2| = 1`; the other sign would give `8m^2-1`.
- Independent computation: I built the Alexander module from the crossings of the standard diagram,
  with exact Laurent polynomials. The result equals the formula, as a polynomial up to units, for
  `a = 3, 5, 7, 9, 11, 13, 17`, and also for the mirror images. Changing the sign of the third
  parameter breaks the match. The same code gives Lehmer's polynomial for `P(-2,3,7)`.

## Steps, all re-derived

- Setup. `a = 1 (mod 4)` gives `2m = a+1 = 2 (mod 4)`, so `m` is odd. Since `a >= 5`, `m >= 3`, and
  `k = m-1 >= 2` is even. Degree `2a`, monic, `Delta(0) = Delta(1) = 1`: correct.
- Step 1. The first term becomes `E^2 + u^2(1-u^2)^(2m-1)`, the second `4m^2 u^2 (1-u^2)^(2k)`. The
  difference is as stated because `4m^2 - 1 + u^2 = D + u^2`. The map `s -> -D/s` fixes `u` and
  negates `v`; `s -> -s` negates both. Correct.
- Step 2. `1+u = X/(2s)`, `1-u = -Y/(2s)`, `XY + s^4 - D^2 = 2s^2(s^2-c)`. Evenness of `k` is used in
  `(1-u^2)^k = (XY)^k/(4s^2)^k` and in `Q(0)`. `B^2` has degree `4k` and the other term is monic of
  degree `4k+2 = 2a`. `B(a) = 2^a a^k`, `B(b) = 2^a b^k`, `B(0) = 2m D^k`,
  `Q(0) = (4m^2-c)D^(2k) = -D^(2k)`. Correct.
- Step 3. `v^2 = u^2 + D <= 4m^2`, and the `u^2` coefficient of `E` is `C(2m,2) = m(2m-1)`. The
  completed square is right: `m(2m-1) - m^2 = m(m-1)`. The bound is strict, also at `u = 0`.
  `L > 0` gives `Q > 0` because `2^a s^(a-1) > 0`. Correct.
- Step 4. Adding and subtracting the two equations gives `E = 0` and `u(1-u^2)^k v = 0`, over the
  complex numbers. All three cases are excluded, the last because `D >= 35`. Correct.
- Step 5. Normalization: with `f` a polynomial with nonzero constant term, degrees force
  `deg f = a`, the extreme coefficients are units, and `Delta(1) = 1` fixes the sign `+`. Then
  `J(s)J(-s) = (1-u^2)^a f(t)f(1/t) = (1-u)^(2a) Delta`. For an irreducible factor `p` of `Q`, its
  multiplicity in `L(-D/s)` is zero, so `mult_p(Q) = mult_p(J(s)) + mult_p(J(-s))`. Each summand is
  at most `mult_p(Q)`, so it equals the multiplicity in `H(s)`, respectively `H(-s)`; the second
  uses that `Q` is even. `H(s)H(-s)` has no other irreducible factors. Hence `deg H = a`, and `a`
  odd gives the constant `-1`. A monic rational divisor of a monic integer polynomial is integral.
  Correct.
- Step 6. `d` divides `D`, so `d` divides every coefficient of `X(dy)` and `Y(dy)`. For the power of
  2: `X = 4y(a+1+y)`, `Y = 4(y-1)(a+y)`, `s^2-c = 4(y(a+y)-m)` at `s = a+2y`, giving
  `2^(4k+2) = 4^a`. The final product `-1` of two integers is right. Correct.
- Step 7. `H` is in `Z[s]`, `b = -a = 1 (mod m)`, `a^k = b^k = 1 (mod m)` as `k` is even, and `2` is
  invertible mod `m`. `m >= 3` divides `e+e'`, which lies in `{-2,0,2}`, so it is `0`. The
  intermediate value theorem gives a zero strictly between `a` and `b`, where `Q > 0`. Correct.

Exact computation for `a = 5, 9, 13, 17, 21, 25` confirmed the identities of steps 1 and 2, the
values of `Q` at `a`, `b`, `0`, the relation `L = Q/(2^a s^(a-1))` at many rational points, and both
divisibilities of step 6. This is a cross-check only; the argument above covers all `a`.

## Consequences and match with the claim

The claim is exactly what is proved. A metabolic Seifert form gives a factorization
`± t^n f(t) f(1/t)`, so its absence rules out algebraic, topological and smooth sliceness. The
condition is the same for the mirror image.

## Weakest points (none is a gap)

1. Step 6, "`2^a` divides `H(±a)` and `H(±b)`": the text does not say how `H(-s)` is handled. With
   `F(y) = H(a+2y)` one has `H(-(a+2y)) = F(-y-a)`, and `y -> -y-a` preserves content; then evaluate
   `F` at `0, 1, -a, -a-1`. The source has this as Lemma 5.1. One added sentence would help.
2. Step 5 compresses the multiplicity argument. The details above fill it in.
3. The proof relies on the imported formula. I confirmed it independently, as described.
