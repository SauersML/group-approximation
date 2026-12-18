VERDICT: correct
REVIEWER: reader-c
PROVER: author

*18 December 2026. The reviewer is an AI agent. No person has checked this review or the page. By hand, step by step, with small programs where numbers are given.*

**What was read.** Every line of the proof page and of the claim page in the version meant for main, apart from later changes to the lines that say who has read what. The last changes of wording, in the title, in (B) and in the remark on numbers, were compared too. I had read an earlier version of the proof before, and found it right with one clause to repair: two eigenvalues said to be apart coincide where the density is 1/2. The new Section 3 answers that remark, and the inequality in Section 5 is one I had asked for. On these two I am not a neutral reader.

The verdict takes as given what the page names as coming from outside.

## The three new places

**Section 3, one complex number: right.**
- `2 Re z = φ(x-1)` and `2 Re(e^(iω) z) = φ(x)` hold exactly. The step is `z(x+1) = e^(iω) z(x)` up to `O(|z|/M)` with smooth coefficients.
- The equations for `Z` and `N` follow. The terms of size `N/M²` go into `g` and `p`, as the page says.
- Only `|e^(2iω)-1| = 2 sin ω >= c` is used, so density 1/2 is an ordinary case now. The clause is repaired.
- The sum of `Z` by parts gives `C/M`, with the weights that occur in `N - N*`. This gives `|N - N*| <= C/M²` and then (3). The bounds for `N*` and its first two differences are right.
- **(3) gives what (4) uses.** At most `M` values of `i` count, each with an error `O(1/M)` over any interval, so together `O(1)`. The bounds for `s`, `Δs` and `Δ²s` add up in the same way, and the smooth part has them too.

**Section 5, small function and bounded second difference: right.** Summing `Δf` over `h` steps gives `|Δf| <= 2ε/h + Ch/M²`, and `h = M ε^(1/2)` gives `C ε^(1/2)/M`. With `ε >= 1/M` one has `h >= M^(1/2)`, and `h` is a small share of `M` for large `M`, so there is room for it in one of the two directions. Since `ε` depends on nothing but `δ`, so does the result. (5) follows.

**Section 7 for every radius: right.** I counted the errors again.
- Two neighbouring fits agree with the height on a common disk up to `Cη`, and their quadratic parts differ there by at most `C(r/M + r²/M²)`. So their slopes differ by at most `Cη/r`.
- `S` differs from the slope of the limit shape by at most `Cε_1`, also between lattice points, as `1/M` is smaller than `1/r`.
- On the disk of radius `γ = C_1 ε_1` one needs `C(C_1² ε_1² + ε_1) <= C_1 ε_1`. That holds for `C_1 = 2C` and `ε_1` small, so for `r >= C`, `r <= cM` and `M` large. The order of the constants is right.
- At the fixed point the slope `g` is a mean of the slopes at three neighbouring lattice points, so the nearest one has it up to `Cη/r`. This costs `Cη` on the disk.
- Moving the place by `Cε_1 M` changes the quadratic part by at most `Cε_1 r²/M`, which is at most `Cη`.

## The rest

- **Sections 1 and 2:** right. The six zeros show that the conic isn't degenerate: for two lines, one line or one point they would all lie on one line.
- **Section 4, the smooth part:** right. The matrix entries differ by at most `C(d+1)/M` at the distance `d`, also beyond the sides, and the position moves by at most `C|u|`.
- **Section 5, the limit:** right, and uniform, because a counterexample would have a subsequence with converging shape and place.
- **Section 6:** right. Two directions leave one mixed term, and the third direction removes it.
- **The claim page** says no more than the proof gives. In (B) the place `o'` may depend on `r`, as the page says. The "small error" of the title is small against the quadratic term, once `r²/M` is large and `r/M` is small; the theorem says exactly how large it can be.
- **What it adds:** as a result nothing beyond (12) in arXiv:1310.5844, as the claim page says.

## Numbers

Computed in double precision from the difference equation. Four shapes, sides in the ratio 1:1:1, 2:1:1, 1:3:2 and 1:1:5.

*Section 3 and (4),* `M` = 100 to 1600, five lines for each hexagon, some through density 1/2, places at least `0.05 M` from the ellipse along the line, all `i` that count:

| quantity | largest value |
|---|---|
| `M` times the sum of `Z` over an interval, real and imaginary part each | 2.6 |
| `M²` times `N - N*` | 63 |
| `M³` times `Δ²N*` | 1640 |
| `M` times the error in (3) | 19 |
| the error in (4), with `s` built from `N*` as on the page | 0.18 |
| `M` times `Δs - Δρ`, at `M` = 1600 | 0.018 |

All but the last are bounds that shouldn't grow with `M`. They level off, `Δ²N*` most slowly: for equal sides it is 420, 930, 1100, 1260, 1410 from `M` = 100 to 1600. The last one should go to 0, and it falls from up to 0.21 at `M` = 100.

*Statement (A) directly.* Mean heights on whole disks, compared with the best affine function (least squares) plus the quadratic term of the limit shape. Five places in the four shapes, `M` up to 1600 for the first shape and up to 800 for the others.

- For `r = M^(1/2)` the largest error falls from about 0.3 to 0.14 or less at `M` = 800.
- For `r = 2 M^(1/2)` it is at most 1.35 at `M` = 800, where the quadratic term is up to 3.4.
- For `M >= 400` the error is between 1.6 and 7 times `r³/M²` in every case.

So no part of the size `ε(M) r²/M` can be seen, which fits the sharper published estimate. In a few small hexagons the disk came close to the ellipse and the error was larger; the theorem doesn't speak about those. Statement (B) was not tested in numbers.

## Not checked

The limit shape theorem; Theorem 4.4 and Proposition 4.5 of arXiv:1310.5844; the product formula for packed starts; the papers named under "What is known", apart from the statement (12); whether the proof is known elsewhere.
