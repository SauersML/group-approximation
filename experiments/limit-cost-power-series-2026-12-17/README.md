# Power series of a limit cost: signs of the coefficients

Small calculations from the night of 17 December 2026. They came from five branches (`calc-spanning-a` to `calc-spanning-e`) that
named no author and no problem; this text was written afterwards, from the programs and their output. Nothing here is a proof.

The function `G(x_1, x_2, ...)`, with `b_i = dG/dx_i`, is the power series solution of

`G = 1/2 sum_i i x_i b_i^2 + 1/4 sum_{i,j} i j x_i x_j (2 b_i b_j + b_{i+j}^2 - 2 (b_i + b_j) b_{i+j})`

that starts with `2 sum_i x_i / i`. The weight of a monomial is the sum of `i` times the exponent of `x_i`.

| Program | What it does | What came out |
|---|---|---|
| `exact.py`, `series.cpp` (`run-a.sh`) | The series with exact fractions up to weight 12, then in long double up to weight 40 | From degree 2 on no coefficient is positive |
| `quad.cpp`, `signs.py` (`run-b.sh`) | The same in quadruple precision up to weight 48; signs of expressions in the `b_i`, exact, up to weight 10 | Again no positive coefficient from degree 2 on. At `x_1 = 1` and all other `x_i = 0` the terms up to degree 48 add up to 1.8957798, still falling slowly |
| `flow.py` (`run-c.sh`) | Signs of the coefficients along characteristics, weights 6 and 9 | Most expressions have coefficients of both signs |
| `labels.py` (`run-d.sh`) | The coefficients as functions of real block sizes; there the sign is turned, so the question is whether they are `>= 0` | No negative value for random sizes (3000, 1500, 300, 40 and 5 samples for 3, 4, 5, 6 and 7 blocks). For 3 and 4 blocks the formula is a quotient of polynomials whose coefficients are all positive (12 and 784 terms in the numerator) |
| `finite.cpp` (`run-e.sh`) | An independent check: the recursion `F(p) = 1/2 sum_e (F(p) - F(p+e))^2` over all partitions of `n`, for `n` up to 62, in long double | `C_62 = 1.9384875`; extrapolated to infinite `n` about 1.8958, which agrees with the series |

`output-a.txt` to `output-e.txt` hold the output of the runs. `signs.py` and `flow.py` print for each expression the constant term, the
numbers of positive and negative coefficients, and the first of each sign.
