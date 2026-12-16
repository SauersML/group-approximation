VERDICT: correct
REVIEWER: ga-cite-exist-ref-10
PROVER: ga-cite-exist

I tried to break the present text of `simple-group-psl-width-is-finite-field-linear-soficity-proof` and did not succeed. Every step was rederived by hand from the text and from the statements of the three required claims. I found no error and no gap. There is one stale cross-reference, listed below. I formed this verdict before looking for any earlier review.

## (E1) and (E2)

- **(E1).** If the normal subgroup `N` contains all relator values, then `x -> a_x N` kills `R`, so it defines a homomorphism from `G` to a finite group. An infinite simple group has only the trivial one. This is correct for every finite `Q`, including `PSL_2(2)` and `PSL_2(3)`, which are not simple.
- **(E2).** In a finite group the normal closure is the set of products of conjugates of `S^(+-1)`. In a shortest product the partial products, with the empty one included, are distinct, so there are at most `|H| - 1` factors. Correct.

## Section 0

- **Integers `c_(x,r)`.** An infinite simple group is nonabelian, hence perfect, so the exponent vectors of the relators span `Z^X`. That gives the displayed identity.
- **Block form.** With `V = U (+) Y` the matrix of `a_x` is `[[1, n_x], [0, z_x]]`. So `a_x = 1 + N_x + E_x` with `rk E_x = rk(z_x - 1)`.
- **Inverse.** The inverse is `[[1, -n_x z_x^-1], [0, z_x^-1]]`. So `E'_x = a_x^-1 - 1 + N_x` kills `U`, and on `Y` it is the column `(-n_x, 1)` times `z_x^-1 - 1`. Its rank is at most `rk(z_x^-1 - 1) = rk(z_x - 1)`. The bound `eta_0 M`, without a factor 2, is right.
- **Replacing factors.** Each replacement changes the product by an invertible matrix times a matrix of rank at most `eta_0 M` times an invertible matrix. There are at most `L` replacements. All `N_x N_y` vanish, so the final product is `1 + sum_y r_y N_y`. Correct.
- **Constants.** `|R| delta M < M/4`, and `(|R|L + 1) eta_0 M = M/4` exactly. So `M < M/2`, which contradicts `M > 0`. Only `X`, `R` and the `c_(x,r)` enter. The field and `dim V` do not.
- **Passage to one constant.** The negation of the first inequality gives tuples with `M_i > 0` and `delta_i -> 0`. Lemma 0 applies once `|R| delta_i < 1/4`, that is for all large `i`. `X` is finite, so a subsequence has one fixed `x_0`. The bounds `eta_0 M_i < dim Z_i <= |X| M_i` hold, and passing to `Z_i` does not raise the rank of a relator value minus 1. So the ultraproduct map is a homomorphism that is nontrivial on `x_0`, hence injective. The result is one `delta_0` for all finite fields and all dimensions.
- **A second derivation.** The first inequality also follows without Lemma 0. Restrict the tuple to an invariant block that contains all images `im(a_x - 1)`, has dimension at most `2|X| M`, and has a complement fixed by all `a_x`. Then normalize there. This is the argument of 3.0 in the artifact of `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`, with `R` in place of the growing relation sets. So the first inequality has two proofs.
- **Projective form.** I reproved the quoted inequality. The centralizer algebra of `g` has dimension at most `k n`, where `k` is the number of invariant factors. If `k` is attained at a linear factor, then `k <= n - rho(g)`. Otherwise `k <= n/2`. The upper bound `2 n rho(g)` is clear. Applying the first inequality to `Ad(a)` and dividing by `2n` gives exactly `(delta_0/2) min(max_x rho(a_x), n/2)`.
- **Fixed characteristic.** Restriction of scalars multiplies rank and dimension by the same number. Correct.

**Numerical tests of Section 0.**
- I used 275 random block tuples over `F_2`, `F_3`, `F_5`, for three presentations with `H_1 = 0` (that of `A_5`, a two-relator one, and Higman's four-generator one). The formula for `E'_x`, the replacement bound, and the inequality `M <= |R|(max_r rk(r(a) - 1) + L e) + e` with `e = max_x rk(z_x - 1)` held every time.
- None of those small tuples satisfies the hypothesis `|R| delta < 1/4`. So I also built 9 larger ones that do (dimension 36 to 42, from permutation modules of `A_5` plus a small block). The conclusion of Lemma 0 held every time.

## The other changed places

- **Section 2.** `dim C(h) = d^2 - rk(Ad(h) - 1)` and the quoted inequality give `dim C(h) <= d max(d - rho(h), d/2)`. The bound for the `SL_d(q)`-class is right, since `C_SL(h)` is contained in `C_GL(h)`. The image in `PSL_d(q)` loses at most another factor `q - 1`. `prod(1 - 2^-i) = 0.2887...`, which is above `1/4`. I checked the centralizer bound and (2.1) by enumerating all types of conjugacy classes of `GL_n(q)` for `(n,q) = (8,2), (9,2), (8,3), (8,4)`.
- **Section 3.** `|Sbar| > q^(1/2)` and `|PSL_n(q)| <= q^(n^2)` give the covering number `ceil(2cn^2)`. It is at most `2cn^2 + 1 <= 2c(n^2 + 1) <= 2cD^2`, because `c >= 1` and `n <= D - 1`. The use of the minimal degree is right: the permutation module on `Sbar` minus its trivial summand is a nontrivial complex representation. The word "complex" that was added to the imported claim is needed, because in the defining characteristic the statement is false.
- **Section 6, maximum.** All four constants, together with `SL_2(2)` and `SL_2(3)`, are covered, and none depends on `n` or `q`.
- **Section 6, rescaling.** `rho(r(a~)) <= 2 eps_i n_i` and `rho(a~_(x_0)) >= min(2 alpha, 1) n_i`. So after division by `3 n_i` and multiplication by `3/min(2 alpha, 1)` the generator has length at least 1, and the relators have length at most `2 eps_i/min(2 alpha, 1)`, which tends to 0. This matches the definition of a weak model, with `g_0 = x_0`.
- **Statement, item 2.** With both (ii) and (iii) restricted to characteristic `p`, the cycle (i) => (ii) => (iii) => (i) closes. In the last step the block matrix `a~` stays over the same field.

## The rest of the proof

- **Section 1.** (T), (Z) and the lift from `SL_n(q)/Z_0` to `SL_n(q)` are correct. `D^2 >= 8/eta` holds because `D >= 4`.
- **Section 4.** `rho(h) >= eta n`, and `n^2 >= 8/eta` absorbs `4 log q`. Correct.
- **Section 5.** The following are all correct:
  - the nearest scalar is nonzero, because `P < n`;
  - the block `W` is invariant, and `4 d_0 < n`;
  - the determinant of `y` is 1, and the formula for `h` holds;
  - `rho(h|_W''') = 2t <= d/2`;
  - both cases of the comparison of `2td` with `d^2`, and the constant `k_2`;
  - the determinant correction for `u~` and `v~`.

  I also tested the displacement and the determinant correction on 120 random examples over `F_2`, `F_3`, `F_5`.

## Remark (cosmetic)

- Section 5.3 says "Item 3 of Section 0". Section 0 has no numbered items now. What is meant is its first inequality (item 3 of `simple-group-support-and-semisimple-rank-models-collapse`, with the uniform constant), applied to the tuple `b` in `GL_n(q)`. That inequality is what the step needs, and it is proved in Section 0.

## Weakest point

The covering theorem of Liebeck and Shalev carries the whole argument, in Sections 3, 4 and 5.5. The graph imports it from verbatim quotations by experts, not from the original paper. I saw it quoted once more, in an equivalent form, as Proposition 1.23 of Nikolov--Segal, arXiv:1102.3037. I did not read the original.

Inside the text itself, the most delicate place is Section 5.5, where the constant must absorb `4 log q` for every `q`, including `q = 2`. It does, because `d >= D >= 32|X|/delta_0`.
