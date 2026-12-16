VERDICT: correct
REVIEWER: op-knots-ref-4
PROVER: op-knots

**Summary.** The presentation, the representation and the determinant identity are right as now written. I
derived the presentation by hand from the diagram, checked the identity exactly modulo `2^61-1` from the literal
relations, and completed the sketched second proof by hand. Points 1-3 at the end are about wording.

## 1. The presentation

- **By hand.** Take the columns in cyclic order `A, B, C, D`, with strand pairs `A: (α,η)/(a,e)`,
  `B: (e,c)/(η,γ)`, `C: (γ,β)/(c,b)`, `D: (b,a)/(β,α)`. Reading each relation as a conjugation by the product
  of the two strands gives `2n`, `2k+1`, `2n+1`, `2k+1` crossings. `B` and `C` have one handedness, `A` and `D`
  the other. So the knot is `P(2n, -m, -2n-1, m)`, which is `P(2n, m, -2n-1, -m)` read in the reverse cyclic
  order. The missing relation for `α` is one Wirtinger relation, so it is redundant and the deficiency is one.
- **Abelianization.** `Z` for the relations as in the claim, free rank 2 for the display on p. 10 of the source. So the
  misprint is real and the correction is right.
- **Alexander polynomial.** From the seven relations: `± t^j (sum_(i<m) (-t)^i)^2` for six pairs `(n,m)`, one
  with `n < 0`. This is the polynomial in the source's Lemma 3.1.
- **The source's Fox derivatives.** I recomputed all seven rows. Rows 3 and 4 (`db`, `dc`), rows 3 and 4 of `Φ(Z)`, and
  footnote 8 belong to the corrected version, as the claim says.

## 2. The representation

`(xy)^k x = y (xy)^k = τ α_0` with `τ = t^(m/p)`, because `y = α_0 x α_0` and `(x α_0)^p = t`. The seven relations
follow for every integer `n`. My script also checks every relation in every case below. For `p = 3` the entries
in the claim agree with `χ(1) = 1, χ(t) = 0, χ(t^2) = 1`.

## 3. The determinant identity, my own computation

`ref4/lib.py`, `t1.py`, `t2.py`: Fox calculus on the literal words, 7 x 7 blocks, column of `e` deleted, modulo
`2^61-1`, at five unrelated values of `t`; then a search for one pair `(c, j)` valid at all five. Every case gave
`det Φ(Z_n) = ± t^j f g h^2`.

| p | (n, m) |
|---|---|
| 3 | (2,3), (5,3), (2,9), (-4,3), (-1,3) |
| 5 | (3,5), (4,5), (6,5), (8,5), (9,5), (4,15), (-4,5), (-6,5), (-2,5) |
| 7 | (4,7), (5,7), (6,7), (8,7), (-5,7), (-9,7), (-6,7) |
| 11 | (6,11), (7,11), (10,11), (12,11), (13,11), (-9,11) |
| 13, 17 | (7,13), (12,13), (-8,13), (9,17), (16,17) |

These cover `a = 1`, `a = p-2`, `a` even and odd, and `b` from `-3` to `3`. A second program (`diag.py`, `t3.py`) builds the full
Wirtinger presentation from plane geometry and agrees in 11 cases, 5 of them with `n < 0`. It shares no code with
`art/twisted.py`.

## 4. The second proof

I read `det4.py` line by line and ran it. It prints `±T^-2` in all four cases, as the text says.

**It expands what the text says.** Put `N = x^(2n) = T x^a` and
`D = X(x) - Y(x) = N(1+x)^2 / ((1-N)(1+xN)(x-1))`. The blocks `b4, b2, b3` are the upper left `2 x 2` corners of
`D^-1 Y`, `D^-1 X Y`, `D^-1`. After column and row operations the matrix `M` in the script is
`1 + V D^-1 U` for the rank-4 perturbation `X(x) - α_0 Y(x) α_0 = D + U V`. So `det M = det(X(x)-Y(y)) / det D`.
The coefficient formulas for `1/(1+x)`, `1/(1+x)^2`, `1/(x-1)` are right for exponents from `-(p-1)` to `p`. The
exponent `p+1`, which occurs when `a = p-2`, is used only with `1/(1+x)^2`, and that formula still holds there.

**The reduction, done by hand.** Let `R = 1 + τ α_0`, and let `ω, δ, κ, ε` be the differences of cocycle values across
the pairs `(η,α)`, `(e,c)`, `(β,γ)`, `(β,α)`.
1. In `B` the map is `P = (1-xy)^-1 x(1-y)R` on one side and `Q = (1-xy)^-1 (1-x)R` on the other, with
   `P + Q = R`. `D` is the same with `x, y` exchanged.
2. The relations force `ε = -δ` and `ω + κ + Rδ = 0`. With `ρ = Rδ`, both `ω` and `κ` are free of `τ`.
3. The remaining operator on `ρ` is `-(X(x) - Y(y)) s^-1`, with `s = (1-y)^-1 (1-yx)(1-x)^-1`.
4. All scalars cancel and `det Φ(Z_n) = ± t^j h^2 det M`.

Numerical test of items 2 and 3 of the text in 10 cases (`t6.py`), `p = 3, 5, 7, 11`, both signs of `n`:
`det(X(x)-Y(y)) (1-t^(2n))(1+t^(2n+1))(t-1)/(1+t)^2 = ± t^j f g`, and each column factor is `t^j h`.
So the second proof holds for all odd `p >= 3`, all `0 < a < p-1` and all integers `b`.

## 5. Statement against source

Compared with the text of arXiv:1502.05077v1: matrices, Lemma 3.2 with its hypotheses, footnotes 7 and 8, Theorem 2.5, Lemmas 4.1
and 4.2, the remark on omitted cases, the date. All quotations are exact. arXiv lists only v1. The claims `h ∈ Z[t]`,
`h(0) = 1` and independence of `n` are right; in fact `h = (1-τ)^2 (1+τ)^(p-2) / (1+t)`.
The factor `1/(t-1)` is right, since `H_0` vanishes and `det(x-1) = ±(t-1)`.

## Wording

1. Proof file, "A second proof", items 3 and 4: "up to explicit scalars" gives no scalars, and item 4 calls
   `det(X-Y)` itself a `4 x 4` determinant. It is `det D` times one. Give `D`, or the identity in section 4 above.
2. Same section: what is "copied here" is a sketch. The hand steps between items 1 and 3 are not written in
   the file. They are correct (section 4 above) and could be added.
3. Claim file, Setting: `a` is both an integer and a generator. Harmless.

**Weakest point.** The proof of record is a citation whose printed matrix computation covers only `p >= 7`,
`a` odd, `1 < a < p-2`. I did not check the two large matrices of Lemma 4.2. The second proof replaces them.
The journal version was not compared.
