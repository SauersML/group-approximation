---
rg: 2
id: mutant-pretzel-twisted-polynomial-formula-proof
kind: route
title: Import of Miller, Distinguishing mutant pretzel knots in concordance, Lemma 3.2
target: mutant-pretzel-twisted-polynomial-formula
requires: []
artifacts:
  - research/artifacts/op-knots/twisted.py
  - research/artifacts/op-knots/twisted.log
  - research/artifacts/op-knots/det4.py
---

**Source.** A. N. Miller, *Distinguishing mutant pretzel knots in concordance*, arXiv:1502.05077v1
(17 February 2015), https://arxiv.org/abs/1502.05077. Read from the arXiv PDF on 2026-12-15. The
journal version was not compared. The result is Miller's, not ours.

**Where each part is.**
- Matrices `x, y` and the map `Φ`: Section 3.1. Presentation: proof of Lemma 3.2 and footnote 8, with
  the misprint for `b` and `c` corrected as explained in the claim.
- Formula: Lemma 3.2, hypotheses "p divides m", "n ≥ (p+1)/2", "p does not divide 2n(2n + 1)", with
  `2n = bp + a`, `0 < a < p-1`, `b >= 1`. The proof is in Sections 3.2 and 4 (Lemmas 4.1 and 4.2).
- `h = det(1 + (y-1) x sum_(i<k) (yx)^i)`, which depends on `k` and not on `n`.
  At `t = 0` the matrices `x, y` are strictly upper triangular, so `h(0) = 1`.
- Footnote 7: "this computation does not depend on 2 being a primitive root mod p, though it does
  use the divisibility relations between p, m, and n and that n ≥ (p+1)/2". It ends: "However, when 2 is
  not primitive mod p, this is not enough to obstruct sliceness for K." That sentence is about
  sliceness, not about the formula.
- The factor `(t-1)^-1`: Theorem 2.5 of the source, as `det(x - 1) = ±(t-1)`.

**Caveat about the source.** The proof of Lemma 4.2 prints the main matrix only for `p >= 7`, `a` odd and
`1 < a < p-2`. It says that `a = 1`, `a = p-2` and `a` even are similar and that `p = 3, 5` can be
computed directly.

**A second proof covering every case.** The reviewer `op-knots-ref-2` proved the formula independently for
all odd `p >= 3`, all `0 < a < p-1` and all integers `b`, negative ones included: a hand reduction to a
`4 x 4` determinant over `Q(t)[T^±1]`, with `T = t^b`, expanded exactly by `det4.py`. This is a
sketch of the reduction. The reviewer `op-knots-ref-4` completed the hand steps separately and outlines
them in the review of this route.
1. Write cocycle values as `(1-g) v_g`. The top arcs have matrices `x, x, y, y`; let `d_1 + ... + d_4 = 0`
   be the successive differences. Put `α_0 = diag(-1, -1, 1, ..., 1)`, so `y = α_0 x α_0` and
   `(xy)^k x = y (xy)^k = τ α_0` with `τ = t^(m/p)`. Twist regions act by affine maps.
2. Columns 2 and 4 each contribute `det(1 + τ^±1 α_0) det(1-y) / det(1-xy)`, which is `h` up to units.
3. What remains is `det(X(x) - Y(y)) / det(D)` up to units, where `D = X(x) - Y(x)`, that is
   `D = x^(2n) (1+x)^2 / ((1 - x^(2n)) (1 + x^(2n+1)) (x-1))`,
   `X(x) = (x + x^(2n)) / ((1 - x^(2n))(x-1))` and `Y(y) = (y - y^(2n+1)) / ((1 + y^(2n+1))(y-1))`.
4. As `1 - α_0` has rank 2, `X(x) - Y(y)` is `D` plus a matrix of rank at most 4. So this quotient is a
   `4 x 4` determinant, with entries polynomial in `p` and `a` over `Q(t)[T^±1]`. It equals `± T^-2 f g` in the four cases `a >= 3` odd, `a >= 3` even, `a = 1`, `a = 2`.

Correction, 2026-12-16: step 3 first said `det(D) det(X(x) - Y(y))`. That was the prover's slip in an edit
made after the review; section 4 of the review has the quotient.

**Check of the formula, evidence only.** `twisted.py` starts from the knot diagram, not from the
presentation above. It computes the determinant modulo `1000003` at four values of `t` and compares
it with `f g h^2` up to `c t^j`. It agrees for `(n, m, p) = (3,5,5), (4,5,5), (6,5,5), (4,7,7),
(5,7,7), (4,15,5), (6,11,11), (9,17,17)`. These include `a` even, `a = 1`, `a = p-2`, and a prime
for which 2 is not a primitive root.
