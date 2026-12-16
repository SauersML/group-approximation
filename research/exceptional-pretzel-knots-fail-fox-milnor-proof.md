---
rg: 2
id: exceptional-pretzel-knots-fail-fox-milnor-proof
kind: route
title: A Cayley transform turns the factorization into an integer polynomial with a forbidden real root
target: exceptional-pretzel-knots-fail-fox-milnor
requires: []
---

This is the proof of S. Saurabh, *Exceptional pretzel knots are not algebraically slice*,
arXiv:2609.34522v2, https://arxiv.org/abs/2609.34522, Theorem 2.5 (Sections 3-5), rewritten.
The theorem and the argument are that author's, not ours. The preprint is unrefereed as of
2026-12-15. One sentence in step 6 was added after the review, at the reviewer's suggestion.

**Setup.** `a = 2m-1`, `b = a+2 = 2m+1`, `k = m-1`, `D = ab = 4m^2-1`, `c = D+2`. Since
`a = 1 (mod 4)`, `m >= 3` is odd and `k >= 2` is even.

**Imported formula.** A. Lecuona, *On the slice-ribbon conjecture for pretzel knots*,
arXiv:1309.0550, Section 4.2 (AGT 15 (2015), pp. 2151-2152): up to units,
`Delta(t) = (t^(a+2)+1)(t^a+1)/(t+1)^2 - m^2 t^(a-1)(t-1)^2`.
It is monic of degree `2a`, with `Delta(0) = Delta(1) = 1`.

1. **Change of variable.** Put `t = (1+u)/(1-u)` and `E(u) = ((1+u)^(2m) + (1-u)^(2m))/2`. Then
   `(1-u)^(2a) Delta(t) = E^2 - u^2 (1-u^2)^(2k) (u^2+D)`.
   With `u = (s - D/s)/2` and `v = (s + D/s)/2` we have `v^2 = u^2 + D`, so this equals
   `L(s) L(-D/s)`, where `L(s) = E(u) + u (1-u^2)^k v`. Also `L(-s) = L(s)`.
2. **An integer polynomial.** Let `X = s^2+2s-D = (s-a)(s+b)` and `Y = s^2-2s-D = (s-b)(s+a)`.
   Let `B = (X^m - Y^m)/(2s) = 2 sum_j X^(k-j) Y^j` and `Q = B^2 + (XY)^k (s^2-c)`.
   Then `Q` is in `Z[s]`, even, monic of degree `2a`, and `L(s) = Q(s)/(2^a s^(a-1))`.
   Moreover `Q(a) = 4^a a^(2k)`, `Q(b) = 4^a b^(2k)` and `Q(0) = -D^(2k)`.
3. **Positivity.** `Q > 0` on `[a,b]`. There `u` runs from `-1` to `1` and `0 < v <= 2m`, while
   `E(u) >= 1 + m(2m-1)u^2`. So
   `L >= 1 + m(2m-1)u^2 - 2m|u| = (1-m|u|)^2 + m(m-1)u^2 > 0`.
4. **Coprimality.** `L(s)` and `L(-D/s)` have no common zero. At one, `E(u) = 0` and
   `u (1-u^2)^k v = 0`. But `E(0) = 1` and `E(±1) = 2^a`. If `v = 0` then `u^2 = -D`, and `E(u)`
   is an integer congruent to `1` mod `D`.
5. **Descent.** Suppose `Delta` factors. Comparing extreme coefficients and the value at `1`,
   `Delta(t) = f(t) t^a f(1/t)` with `f` in `Z[t]` monic of degree `a`.
   Let `J(s) = (1-u)^a f((1+u)/(1-u))`, so `L(s) L(-D/s) = J(s) J(-s)`.
   Let `H` be the monic gcd of `Q` and `s^a J` in `Q[s]`. By step 4, each irreducible factor of
   `Q` has the same multiplicity in `Q` as in `J(s)J(-s)`. Since `Q` is even and `Q(0) != 0`,
   `Q(s)` is a constant times `H(s)H(-s)`. Hence `deg H = a`, which is odd, and
   `Q(s) = -H(s)H(-s)`. By Gauss's lemma `H` is in `Z[s]`.
6. **Endpoint values.** For `d` in `{a,b}`, every coefficient of `Q(dy)` is divisible by `d^(2k)`,
   and every coefficient of `Q(a+2y)` by `4^a`. Contents are multiplicative, so `d^k` divides
   `H(±d)`. For the power of 2 put `F(y) = H(a+2y)`; then `H(-(a+2y)) = F(-y-a)`, and
   `y -> -y-a` preserves content, so `2^a` divides every coefficient of `F`. Evaluating `F` at
   `0, 1, -a, -a-1` shows that `2^a` divides `H(±a)` and `H(±b)`. As `d` is odd, `2^a d^k` divides `H(±d)`.
   Since `H(d)H(-d) = -(2^a d^k)^2`, we get `|H(±d)| = 2^a d^k` and `H(-d) = -H(d)`.
7. **Contradiction.** Write `H(a) = e 2^a a^k` and `H(b) = e' 2^a b^k` with signs `e, e'`.
   Modulo `m`, `a = -1` and `b = 1`, so `H(b) = H(-a) = -H(a)`. As `k` is even this gives
   `e' 2^a = -e 2^a (mod m)`. Since `m >= 3` is odd, `e' = -e`. So `H` has a zero in `(a,b)`, and
   there `Q = 0`, contradicting step 3. QED

**Consequences.** Algebraically slice knots satisfy the Fox-Milnor condition (Fox-Milnor 1966,
Levine 1969). The condition is unchanged by mirror image.

**Evidence only, not used in the proof.** Exact computation (2026-12-15) confirmed steps 1, 2 and
the divisibilities in step 6 for `a = 5, 9, 13, 17`. The imported formula agreed, at
`t = 2, 3, 5` and up to units, with a determinant computed from the Wirtinger relations of the
standard diagram for `a = 3, 5, 7, 9`.
