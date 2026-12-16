VERDICT: correct
REVIEWER: op-knots-ref-6
PROVER: op-knots

The verdict covers the four items of the Claim, the two consequences and the whole route. Three passages of the
claim page need new wording before landing (A, B, C); none of them is used in the proof.

**Checked by hand.**
- Step 0, Step 1: both directions. `q` prime to `ord(y)` gives `y` in `<y^q> = <x^p>`. Fine.
- Step 2 against arXiv:0902.2195v1, (4), (5): `w_2 = a b^-1 a^-1 b`, relation `a w_2^n = w_2^n b`. Substitution, inversion
  and `m = -n` are right. `m = -1` reduces to `aba = bab`. Fox calculus gives `(2m+1) - m(t + 1/t)` for all `m`, which
  fits `4_1, 6_1, 5_2, 7_2` for `m = 1, 2, -2, -3`, and determinant `|4m+1| = |1 - kl|`. The 4-plats `[1,1,2m]` and
  `[2,2|m|-2,1]` give the crossing numbers. Odd `l` is covered by `J(2,l) = J(-2,l-1)` and the mirror image.
- Step 3. Fine.
- Step 4: every line. It is an identity of fractional linear maps with nonzero determinant, so it holds at all points
  of the line, also at `∞` and the poles. For `p = 3, m = 2` I followed all 4 points.
- Step 5: every line. For `p = 3, m = 1` I followed all 5 points with an explicit `g`.
- Step 6: `ψ(n) ~ n`, `θ(n) ~ n`; both directions; the error terms are uniform; `log M = log c + O(1)`.
- Step 7. Fine. Step 8: `q*q = q`, bijective right translations, `R_{x*y} = R_y R_x R_y^-1`. Fine.

**Checked by machine** (own script `ref6/s.py`, all pairs in `S_n`, `n <= 8`): counts `40, 40, 36` for `σ = 3, 4, 5`
among `0 < |m| <= 60`, and `σ > 6` exactly for `±30, ±60`, as stated. No conflict with item 2 for `|m| <= 900`, as far as
`n <= 8` can show. `σ(K_-60) = 9 = π + 2`, `σ(K_60) = 8 = π + 1`, `σ(K_30) = 7 < π + 1`.
Independent data: the table in Section 6.2 of T. M. Morris's thesis (Temple) agrees for `3_1, 4_1, 5_1, 5_2, 6_1, 7_1, 7_2`.

**To repair on the claim page.**
- A. "What was known", "For all knots there are bounds by N. Broaddus": not in the final version. arXiv:math/0401120v4,
  Theorem 1, is only for "decompositionally linear" knots, and thanks readers for errors found in an earlier version.
  Only the bound of G. Kuperberg is for all knots.
- B. "What was known", "We found no lower bound": there is one. K. Ishikawa, T. Morifuji, M. Suzuki, arXiv:2310.10936v2,
  Proposition 2.11: if `|G|` divides `p`, every homomorphism from the group of a `(p,q)`-cable to `G` has cyclic
  image. With `G = S_n`, `p = n!` this gives `σ > n` for cables of nontrivial knots. The growth law, the twist knots and
  the torus formula are not there. Morris's thesis also lists `σ` for most knots up to 7 crossings.
- C. "Open", first point: the question and the remark on short proofs are printed in J. Hass, J. C. Lagarias, N. Pippenger,
  arXiv:math/9807016, Section 11. Cite them.

**Small points.**
- "Open", last point: the gap is also there when all small prime powers divide `m`: `m = 60` gives only `7 <= σ <= 8`.
- "Picture": `w` acts on `π + 1` rooms as described only if `π` does not divide `2m+1`; say this first. "All these hotels" should be
  "the hotels with `p + 1` rooms, `p` an odd prime not dividing `m(2m+1)`".
- "Who can use it": "how large the search has to be" is exact for torus knots only, and holds for coverings, not for
  colourings, where `σ` is only a lower bound.
- Title: "about e^n" means `e^((1+o(1))n)`.

**Weakest point.** Step 2 rests on a cited presentation; I tested it as above but did not derive it from a diagram.
My literature search was short (about nine queries), so novelty is not certified.
