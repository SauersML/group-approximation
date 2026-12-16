VERDICT: correct
REVIEWER: ga-cite-exist-ref-9
PROVER: unknown-earlier-lane

Reviewed: the claim `simple-group-psl-width-is-finite-field-linear-soficity` and its proof page, Sections 0 to 6, all items of the theorem.

## Result

The theorem follows from the proof. I found no false step that affects it, and no counterexample. The defects below are in wording and in citation. One of them (D1) matters for how the graph records dependencies: the proof needs a uniform version of a required claim whose statement gives only a fixed-field version. The proof page does supply the missing argument, by rerunning lemmas on that claim's proof page. I checked those lemmas and wrote the argument out below, so I do not count it as a mathematical gap. Someone who only accepts the literal statements of required claims should treat D1 as a citation gap to be closed by an edit.

## What I checked, by section

**Section 0, uniform collapse.** I rederived it without using the required statement.
- Take a tuple `a` in `GL(V)^X`, `M = max rk(a_x - 1)`, `U` the common fixed space of the generators, `L` a bound for relator lengths, and suppose every relator has rank at most `delta M`. Then `dim V/U <= |X| M`.
- If every `a_x - 1` has rank at most `eta M` on `V/U`, then `a_x = 1 + N_x + E_x`, with `N_x` a corner map, `N_x N_y = 0` and `rk E_x <= eta M`. The inverse has error rank at most `2 eta M`. A word of length `m` equals `1 + sum e_x N_x` up to rank `2 m eta M`. Since `H_1(G) = 0`, each `N_x` is a fixed integer combination of the relator corners. So `M <= |R|(delta + 2 L eta) M + eta M`.
- With `eta = 1/(4|R|L + 2)` and `|R| delta < 1/4` the right side is less than `M/4 + M/2`, a contradiction. So some generator has rank above `eta M` on `V/U`, and normalized rank at least `eta/|X|` there, while relators have normalized rank below `delta/eta`.
- None of these constants involves the field or the dimension. A sequence of bad tuples over varying finite fields therefore gives a nontrivial homomorphism from `G` to a rank ultraproduct over varying finite fields. It is injective because `G` is simple. This gives one `delta_0` for all finite fields. In one characteristic, restriction of scalars multiplies rank and dimension by the same factor.
- Projective form: `n min(rho, n/2) <= rk(Ad(g) - 1) <= 2 n rho` holds over every field, including when no eigenvalue lies in the field. The adjoint tuple is over the same field, so the same `delta_0` applies.

**Section 1.** The template exists because `G` is perfect. `J`, `J'` and the words depend only on the presentation. The centre trick is right: `[sz, v] = [s, v]` is a product of `2k` conjugates. Passing from `SL_n(q)` to `SL_n(q)/Z_0` can only lower the width.

**Section 2.** `dim C(h) <= d max(d - rho, d/2)` and `|GL_d(q)| >= c_0 q^(d^2)` with `c_0 = 0.2887...`, for every `q`, also `q = 2`. A `GL`-class splits into at most `q - 1` `SL`-classes of equal size, and the map to `PSL` is at most `(q - 1)`-to-one. So (2.1) holds for all `d >= 2` and all `q`. See D2 for the reason given in the text.

**Section 3, `n < D`.** This uses no soficity hypothesis. If all relators are central, `G` has no nontrivial finite quotient, so the generators are central and all commutators are 1. Otherwise the class is nontrivial in `PSL_n(q)`, which is simple except for `SL_2(2)` and `SL_2(3)`. Those two are excluded and handled as finite groups. The bound `|S| - 1 >= c' q^(n-1)` uses the complex permutation module of the class. The threshold on `q` depends only on `c'`.

**Section 4, proportional case.** `rho(h) >= eta n` with `eta = delta_0/(16|X|)`. The lower-order term `4 log q` is absorbed because `D^2 >= 8/eta`. The group is `PSL_n(q)` with `n >= D >= 35`, so it is simple, and the covering theorem is applied to a nontrivial class. `k_1` depends only on `c`, `delta_0` and `|X|`.

**Section 5, near-scalar case.**
- The nearest scalar is nonzero, because `rk(a_x - 0) = n > P`.
- `W` is invariant under each `b_x` and its inverse, `V = W (+) W'` with `W'` fixed pointwise, and `dim W <= 2|X|P < n/4`. So the moved subspace is always small here. When it is not small, `P >= n/(8|X|)` and Section 4 applies. The two cases are exhaustive.
- `y` has determinant 1. `h = [r(a), y]` does not see the scalar in `r(a) = lambda r(b)`. On `W (+) W_1` it is `h_0 (+) h_0^-1`, so it has determinant 1 and `rk(h - 1) = 2t`. The fixed space has dimension at least `d/2`, so `rho(h) = 2t`.
- `d = max(4 d_0, D) <= n`, and `2td >= delta_0 d^2/(4|X|D)` in both subcases. The second subcase uses `P >= 1`. The choice of `D` absorbs `4 log q`. The covering theorem is applied to the simple group `PSL_d(q)`, `d >= 35`.
- The determinant corrections are diagonal and sit on the complement of `W`, where the words act trivially. They commute with each other and disappear in the commutator.
- The final count `4 k_2` is right.

**Section 6.**
- (i) => (ii): the maximum is over quantities that depend only on the presentation and on absolute constants.
- (ii) => (iii): the triangle inequality for a conjugation-invariant length.
- (iii) => (i): `a (+) 1 (+) a^(-T)` has determinant 1, and it is a homomorphic construction, so relator values have the same shape. The middle block forces `rk(a~ - lambda) >= n` for `lambda != 1`. `rho` is a conjugation-invariant length on `PSL`. One rescales it by a constant to get separation at least 1 on a fixed generator.
- The three implications close the cycle. Item 2 follows in the same way.

**Where the hypotheses are used.** Finite presentation: `|R|`, `L`, the integers `c_(x,r)`, and the existence of one relator that is bad along the sequence. Simplicity: `H_1(G) = 0`, no nontrivial finite quotient (with `G` infinite), and injectivity of the ultraproduct homomorphism.

## Small computations

- All conjugacy classes of `SL_2(q)`, `q = 2, 3, 5, 7`, and of `SL_3(2)`, `SL_3(3)`: no violation of the `SL` or the `PSL` class bound.
- Near-scalar construction on random tuples in dimension 18 over `F_2`, `F_3`, `F_5`, built from the definitions: localization, `det y = 1`, `rk(h - 1) = 2t = rho(h)`, and the corrected commutator identity. All 24 usable samples of 60 passed. The others had a trivial tuple, a trivial relator or too large a moved space.
- The inequality for `Ad` on 238 random matrices of size 2 to 4, and the word expansion of the corner lemma on 150 random block tuples: all passed.
- Covering in `PSL_2(5)`, `PSL_2(7)`, `PSL_2(11)`, `PSL_2(13)`, `PSL_3(2)`, `PSL_3(3)`: every nontrivial class covers in at most 3 steps, and `k log|S|/log|G|` is at most 2.28.

These are sanity checks on small cases, not evidence for the uniform statement.

## Attempts to break it

I looked for tuples where the constants could degenerate: transvections with `P = 1` and `n` or `q` unbounded; tuples with only scalar relators; matrices with no eigenvalue in the field; tuples in an abelian corner; unipotent tuples of growing class; and `q = 2`, where no scalars are available. Each is covered by the case that should cover it.

## Defects

**D1. Citation, should be fixed. Section 0 and Section 1.** The required claim `simple-group-support-and-semisimple-rank-models-collapse` states `delta_0` for one fixed field `F`. The theorem needs it uniform over all finite fields. The proof takes this from Lemmas 2.1 to 2.3 on that claim's proof page and says the last one "runs verbatim" for varying fields. That is true (see above). It is still a dependence on the inside of another proof, not on its statement. The facts (E1) and (E2) are also taken from a proof page. Suggested fix: state the uniform version as part of the required claim, or include the short argument here.

**D2. Wrong reason, true conclusion. Section 2, first bullet.** The text derives `|h^SL| >= |h^GL|/(q - 1)` from `|C_GL(h) : C_SL(h)| <= q - 1`. In fact `|h^SL| = |h^GL| |C_GL : C_SL|/(q - 1)`, so what is needed is that the index is at least 1. The upper bound on the index gives the opposite inequality. The stated bound is correct.

**D3. Imprecise statement, item 2.** It restricts `Q` in (ii) to `SL_n(p^e)/Z_0` but does not say that (iii) is restricted to `PSL_n(p^e)`. It must be. With (iii) over all `q`, the item would say that not `F_p`-linear sofic implies not linear sofic over finite fields, which is not proved.

**D4. In the required claim `liebeck-shalev-normal-subset-covering`, item 3.** "Nontrivial representation" must mean a complex representation. As written it is false over fields of the defining characteristic: `PSL_2(2^e) = SL_2(2^e)` has a faithful representation of degree 2 over `F_(2^e)`. Section 3 uses only the complex case.

**D5. Overstated or outdated remarks in the statement, outside the theorem.**
- "A counterexample to `fg-simple-weakly-sofic-groups-are-sofic` can get no room ...": that claim is about finitely generated groups, and this theorem covers only finitely presented ones.
- "Class-size bounds for `Sp`, `SU` and `Omega` remain open on that node": the node named there now lists them as resolved.

**D6. Trivial.**
- Section 3: `k <= 2cD^2` ignores rounding. It is fine for `c >= 1`, which one may assume.
- Section 6: the maximum leaves out `SL_2(2)` and `SL_2(3)`, which Section 3 treats separately. They add a fixed constant.
- Section 6, (iii) => (i): the rescaling of the length is not mentioned.

I did not review the other remarks under "What it settles" and "Scope", in particular those about the binary Leavitt unit group and about which groups are known to satisfy (i).

## The covering theorem and its source

I could not get the text of the Annals paper itself; only its abstract page was readable. I read two texts that quote its Theorem 1.1.
- A. Maroti and L. Pyber, arXiv:2003.14270v2, page 1: "there is a constant c such that whenever S is a non-trivial normal subset in a non-abelian finite simple group G then S^k = G for any integer k at least c · (log|G|/log|S|)". A trivial normal subset is defined there as one equal to the identity.
- The review of the Annals paper reproduced on the MaRDI portal, which states Theorem 1.1 in the same form.

Item 1 of the required claim agrees with both: absolute constant, every `k` above the bound, nonabelian simple groups, any nontrivial normal subset. The same page of Maroti and Pyber reports a result of Rodgers and Saxl: for nonsolvable `SL(n,q)` and `PSL(n,q)`, classes with `prod |C_i| >= |H|^12` have product `H`. So for `PSL_n(q)`, the only family used here, the constant can be taken to be 12, by a source independent of Liebeck and Shalev.

For item 3 I read N. Nikolov and L. Pyber, arXiv:math/0703343, page 2. It gives `k >= c q^r` for the minimal degree of a representation, citing Landazuri and Seitz, in the setting of Gowers' quasirandom groups. That setting supports the reading in D4.

## Weakest point

The uniform `delta_0` of Section 0. Every constant in the theorem depends on it, it is obtained by contradiction and so is not explicit, and the page proves it only by pointing into another proof (D1). I checked that argument in full and it holds. The second external support is the Liebeck and Shalev theorem, which I could compare only with quotations.
