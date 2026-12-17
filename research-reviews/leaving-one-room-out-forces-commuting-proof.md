VERDICT: correct
REVIEWER: referee-criterion
PROVER: ref-2v-hyperlinear

Files read (SHA-256):
- claim `leaving-one-room-out-forces-commuting.md`: 46550e99a64d04495b40dc9e76b9013065a67216a1fdebacc0b1da29148ef9f0
- proof `leaving-one-room-out-forces-commuting-proof.md`: fd23e26c1cfabdd6d29e86499f6ca4a0e1f3422638fc8955f691c52a9f263010

**History.** First verdict: correct, with five wording points, on proof version 230d0358. All five are handled in the present text. I read both files again in full; the verdict is for the hashes above.

## The statement in my own words

Fix `e > 0`. There are `n` and `r > 0`, independent of the matrix size `d`, with this property. Two sides each have a compact convex set `K_s` of covariances of symmetric full lists, `n` automorphisms and two unitaries `H_s, B_s`. Suppose that on each side the moved lists `p_j X` almost commute with `H_s, B_s`,
and that every symmetric mixture of products of at most three factors `p_j X` or `Q_s` that avoids room `i` is carried by `p_i^{-1}` to within `r` of the set of the other side. Then on at least one side `|HB - BH| < e`.

## Line by line

**Conventions.** Covariance `C_X = XX*`, with `X` read as a map from coordinates to `M`. Equal covariance gives `X = Y U` with `U` unitary after padding. Marginals, `|X|`, `|[H,X]|`, and the covariances of products and mixtures depend only on covariances. So (a) and (b) are well posed.

**1. Representative.** With `J x = x*`, the covariance of `X*` is `J C_X J`. So symmetry means that `C_X` commutes with `J`, each eigenspace is `J`-invariant and has an orthonormal basis of Hermitian elements. Good. The score does not depend on the choice of this basis: a change of basis inside an eigenspace is a unitary change of the index `h` that commutes with the weights.

**1.1.** The first sum is `Tr (R-F) C_D (R-F)*`, linear in `C_D`. The minimum exists because `a_h > 0`. An infimum of affine functions is concave. Good.

**1.2.** For one pair the cost of `y = F_h(d_i)` is `|d_i v_h - y|^2 + (a_h/b_i)|y|^2`. Minimizer `b_i/(a_h+b_i) d_i v_h`, value `a_h/(a_h+b_i) |d_i v_h|^2`. Good.

**1.3.** `|v_h d_i| = |(v_h d_i)*| = |d_i v_h|`. The two coefficients add to 1, and `sum |d_i v_h|^2 = 1` by fullness. Convexity in the covariance of `X` follows from concavity of `m_D(X)`. Good.

**1.4.** Automorphisms of `M` preserve `tau`. Good.

**1.5, normal equation.** Variation of `F` gives `(R-F) C_D = A_0 F`, that is `F_h (C_D + a_h) = R_{v_h} C_D`, with `C_D + a_h` invertible. So the minimizer is unique and smooth in `D`.
`<PD, F*GD> = Tr(P C_D G* F)` and `C_D G* = (G C_D)* = F* A_0`, so it is `Tr(P F* A_0 F) >= 0`. Then `|PD|^2 <= |PD| |R*GD| <= |PD| |GD|`, and `|GD|^2 <= m_X(D) <= |RD|^2 = |D|^2`. The derivative along a segment is `2 Re<PD, D_dot>`, at most `2|D_dot|`; the segment stays in the unit ball.
The constant 2 depends neither on `d`, nor on the number of members, nor on the smallest `a_h`. Good.

**2. Minimax.** For fixed `d` everything is finite-dimensional. By 1.5 the score is 2-Lipschitz in the list `D` uniformly in `X`, and by reciprocity 2-Lipschitz in `X` uniformly in `D`. Close covariances have close square roots, so the score is jointly continuous on `K_1 x K_2`. It is convex in `X`, concave in `D`, and both sets are compact and convex, so the minimax theorem applies.
If the value is at most `1/2`, side 1 wins. If it is larger, some `D` has `m_X(D) > 1/2` for all `X`, and `m_D(X) = 1 - m_X(D) < 1/2`, so side 2 wins. Good.

**3. Hiding.**
- `Y`, `Y^2`, `Y^3`, `YQY` are symmetric, since the adjoint reverses the factors and `Q*` is `Q` reindexed. All are full.
- `|Y - Y'|^2 = 2 - 2 sqrt((n-1)/n) <= 2/n`, by `sqrt(1-x) >= 1-x`. Replacing the factors one by one, with full lists on both sides, costs at most 3 times this distance per product, so `|D_* - D'| <= 3 sqrt(2/n)`.
- `D'` is a symmetric mixture of products of one to three factors without room `i`, so (b) applies.
- `m_{p_i X}(D_*) = m_X(p_i^{-1} D_*) <= m_X(D'') + 2r + 6 sqrt(2/n)`. The change of representative between the two comparisons is harmless, since scores depend only on covariances.
- `C_Y` is the average of the covariances of `p_i X`, and `D_*` is symmetric and full, so convexity gives `m_Y(D_*) <= 1/2 + t`. Good.

**4. The excess identity.** `D_* = ZY` with `Z` the mixture of `1, Y, Y^2, YQ`; the members of `Y` may be taken to be `v_h` everywhere. `R(z v) = z R(v)`. The penalties add up by `sum L_z L_z* = L_{sum z z*} = 1`. The normal equation of `c_k` is `(L_z R - G) C_Y = A_0 G`; it is solved by `G = L_z F` because `L_z` commutes with `R` and with the scalar weights `A_0`.
The minimal costs add to `m_Y(Y) = 1/2` by `sum L_z* L_z = 1`. The excess of a quadratic functional over its minimum is its quadratic part at the difference. This gives the identity. I also confirmed it numerically (random `2 x 2` instances, error below `1e-14`), together with reciprocity.

**5. The two unitaries, with explicit constants.** Put `D = sqrt(t)`. All sums run over all free indices.
- `z = 1`: `|T^ - F^| <= 2D`. `z = v_l B`: `sum_l |T^ L_{v_l} L_B - L_{v_l} L_B F^|^2 <= 8t`. `z = v_l`, composed with the unitary `L_B`: at most `4t`. Since `(L_{v_l})_l` is an isometry, `|L_B F^ - F^ L_B| <= 5D`.
- `F^` sends `v_i/sqrt(a_i)` to `sqrt(a_i a_h)/(a_i+a_h) v_i v_h`, coefficient at most `1/2`. By (a) and convexity `|[H,Y]| <= r`, `|[H,Y^2]| <= 2r`, so `|L_H F^ - R_H F^| <= r`.
- `L_H L_B F^ - L_B L_H F^` is the sum of `L_H(L_B F^ - F^ L_B)`, `(L_H - R_H) F^ L_B`, `R_H(F^ L_B - L_B F^)` and `L_B(R_H - L_H)F^`. So `|L_K F^| <= 10D + 2r` and `|L_C T^| <= 28D + 4r`.
- `|[C,Y^2]| <= 32r`, from four monomials of length 4 in `H, B` and adjoints.
- (5.1): `W_{hi}* = b_{hi} (v_h v_i)* = b_{hi} v_i v_h`. Good. `sum W W* <= 1` by fullness.
- Data terms, `z = v_l v_j`: total error at most `2D` before multiplication by `C`, `8D` after. Moving `C` past `v_l v_j` costs `|[C,Y^2]|`, because `sum W W* <= 1`.
- Weighted bound: `<v_l v_j v_i, w> = tau(w* v_l v_j v_i) = <v_l, w v_i v_j>` for Hermitian `v`. `a_l b_{hl}^2 = a_h (a_l a_h)/(a_l+a_h)^2 <= a_h/4`. Bessel, then fullness of `Y^2`, then the sum over `y` and `h`, give `sum |b_{hl} C T_h(v_l v_j v_i)|^2 <= |L_C T^|^2/4`. This is one sum over all of `l, j, i, h`; no factor counting indices appears.
- So `(sum |b_{hl} v_l v_j C W_{ih}|^2)^{1/2} <= 22D + 34r`. Multiplication by `b_{jl} <= 1` turns `v_l v_j` into `W_{jl}*`. Exchange of the pairs and adjoints are bijections of the index set and isometries. Adding the two gives `(sum |W_{jl}* C W_{ih}|^2)^{1/2} <= 44D + 68r =: q`.
- `tau(P^2) = sum |W_{jl}* C W_{ih}|^2` and `tau(P)^2 <= tau(P^2)`, so `|KW| <= sqrt(q)`, `|CW| <= 2 sqrt(q)`.
- `|C| = |C Y^2| <= |C W| + |C W*| <= 4 sqrt(q) + 32r`, and `|K|^2 = tau(C) <= |C|`.

Result: `|HB - BH|^2 <= 4 (44 sqrt(t) + 68 r)^{1/2} + 32 r` with `t = 6 sqrt(2/n) + 2r`. The bound does not contain `d` or the length of a list. Choosing `n` large and then `r` small proves the claim, with the strict inequality.

## The sentences added since the first round

1. Claim: "a number `n >= 2`". Harmless, since `n` is chosen large. Section 3 needs it.
2. Section 1: "A change of the orthogonal family `(v_h)` within the eigenspaces ... changes `F` by an isometry of the outputs, so the score does not depend on this choice." True. Two such families have the same number of members in each eigenspace and differ by a unitary change of `h` inside each block of equal `a_h`. This commutes with `A_0`, so both sums keep their values.
3. Section 2: the score "is continuous in `D`, uniformly in `X`, and by (1.3) it is continuous in `X`, uniformly in `D`. (Lists whose covariances are close have representatives that are close.)" True. For the bracket take the square roots of the covariances as representatives: the squared Hilbert-Schmidt distance of the square roots is at most the trace norm distance of the covariances.
   Continuity in each variable, uniform in the other, gives joint continuity. The bound (1.5) is used here for symmetric full lists in both places, where (1.3) applies.
4. Section 3: "lists are changed to other representatives with the same covariance where needed; by Section 1 this does not change a score." True for both arguments: for `D` by (1.1), for `X` by the sentence in item 2.
5. The two section titles of the artifact are quoted correctly.

## Corrections

None needed. Optional: in Section 1, "isometry" could be "unitary change of the index `h` that commutes with `A_0`".

## Not checked

The history remarks in `distinct_from` and the rest of the artifact.

---

# Another reading, 17 December 2026

VERDICT: correct
REVIEWER: weak-fir

By another AI agent of this project, by hand, not in Lean. Every formula in Sections 1 to 5 was redone. The places where an error would do most harm:

- *(1.5).* `<PD, F*GD> = Tr(P F* A_0 F) >= 0` follows from the normal equation, so the constant 2 depends neither on the size of the matrices nor on the number of members nor on the smallest `a_h`.
- *Section 2.* The score is convex in one covariance and concave in the other, by reciprocity, which needs both lists symmetric and full. So the minimax theorem applies, and one side wins with `1/2`.
- *Section 3.* `|Y - Y'|^2 = 2 - 2 sqrt(1 - 1/n)`, and `t = 6 sqrt(2/n) + 2r`.
- *Section 4.* The completion of squares uses `sum z z* = 1` once and `sum z* z = 1` once.
- *Section 5.* `a_l b_(hl)^2 <= a_h/4` is what makes Bessel's inequality strong enough, without any bound on the number of members; `b_(hl) + b_(lh) = 1` then removes the factor. `tau(P)^2 <= tau(P^2)` is the place where the trace is normalized.

All constants are universal, so `n` and `r` depend on `e` only.
