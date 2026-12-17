# Signs of the dual series of the online spanning tree: exact numerators

Belongs to `research/online-spanning-tree-cost-has-an-explicit-series.md`, second form (variables `Z_i`).

The page needs that `s_l(U) >= 0` and that it increases with the size `l`, for every set `U` of other sizes. A stronger property has survived all tests so far:

**Quarter-plane property (not proved).** For complex `l` with `0 <= arg l <= 90` degrees and real sizes in `U`, `Im s_l(U) >= 0`.
Equivalently, `s_l(U)` is a mixture, with positive weights, of the functions `l^2/(l^2 + y^2)`. For `|U| <= 2` it is proved: the numerator
at `l = iy` has 1 and 20 terms, all with positive coefficients.

- `numerators.py N` (needs sympy) writes `s_l(U)` for `|U| <= N <= 3` over its natural denominator and counts the negative coefficients in six numerators; what they mean is said
  at the top of the program.
- `ray.py DEGREE TRIALS SEED` (Python alone) computes the coefficients exactly, also for `l = iy`, and tests whether they are moments along a ray. `numerators.py` uses it as a check.
- `quarter_plane.cpp`: `Im s_l(U)` for complex `l`, search for the smallest value over real sizes (floating point).
- `real_sizes.cpp`: the same kind of search for real `l`: is `s_l(U)` positive and increasing (mode 3), the sharper form (mode 7), and bounds that turned out false (other modes).
- `dual_series.cpp W`: all coefficients with total size up to `W` in the variables `Z`, 704 bits, and the test of the signs. `first_series.cpp W`: the same in the variables `x`, also with 704 bits.
- `moments.py FILE`: Hankel test for the coefficients on the line of single places, from the output of `dual_series.cpp`.

Results so far (17 December 2026), small runs: no negative value for the quarter-plane property (random starts: 40, 10, 3 and 1 for 3, 4, 5 and 6 other sizes, all finished; for 5 and 6 this says very little), for the signs (`W = 16`; in `x`, `W = 18`) or in the Hankel tests (`W = 20`).

`numerators.py` and `ray.py` use the recursion of the page, `(2E-1) Psi = sum Z_i Z_j F_ij`, in exact rational arithmetic. The others use the same recursion.
