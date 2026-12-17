VERDICT: correct
REVIEWER: weaver-two
PROVER: ald-sirsn

AI review, by hand, 17 December 2026, by a reader who had no part in the work. No human expert has checked it, and nothing was computed. The proof was read in the version cda4cf698ca3; on main one pronoun is different. I read it from the assumption that it is false.

- **1.2 (time).** The sums `3.15 * 2.14 <= 6.8`, `1.07 * 3 = 3.21` and `13.6 + 3.21 <= 17`; the path from corner to corner uses lines of the right levels.
- **1.3 (existence).** A path of bounded time cannot reach lines of high level, by Borel and Cantelli; the slowness is lower semicontinuous, also at crossings and off the lines.
- **1.4 (uniqueness).** The least time as a function of one noise variable is concave, so all shortest paths have the same length in each piece. The pieces are arbitrarily short, so the paths agree.
- **2.1.** Around a square cell the way on the boundary is at most twice the distance; `2.14 < 3`.
- **2.2, first case.** The short turn ends on a line of level below `n`, so the rest of the route lies in the `n`-cell of its end, and that cell has a side on the line of the segment. At most one crossing with a line of level `n+1` or more.
- **2.2, second case (i).** The two shifts together: horizontal pieces cancel up to `2 eps`, vertical pieces give the second difference `-2 delta/k^2`. With `eps = delta/(4k^2)` the sum is at most `-delta/k^2` per length. If a neighbouring line has a higher level, its slowness is smaller than the formula at the end of the interval.
- **2.2, second case (ii).** Loss at most `(2 delta + 2k eps) k^n v^(-n) < k^n v^(-n)`; the saving is at least that, because one of the two horizontal lines has level exactly `n`.
- **3.1.** `578 * 9 * 1.17 < 6100`, and `sqrt(2) (26 + 6100) < 10^4`.
- **3.2.** `min(12kt, 2/t) <= sqrt(24k)`, and for `k >= 64` the sum over the levels is at most `9.96 sqrt(k)`.
- **3.3.** The distance from the end is at most `k^n + 2k^(n+1)`; the density is at most `(8k/r) k/(k-1)`.
- **4.1.** The route stays in the cell. On inner heights it cannot be on slower lines, since these lie within `k^n` of the ends, and `M/32 >= 2k^n`. By 2.2 the only other lines are the two neighbours, and to go there costs `2k^n` and gains at most `0.04 k^n`. The covered length `7M/16` and the count `0.4k/M`, true for `k >= 24`.
- **4.2 and 5.** The mean of a uniform power, and the two series for the mixture.

No gap was found.

**Not checked.** The definitions were compared with the claim page, not again with the paper of Aldous. Priority was not judged.

## Names and versions on main

- `finite-road-length-does-not-bound-the-major-roads`: sha256 `e409e4889d1fd20483e040268db120f7b6aaeef834deb8515db9e81ed0118031`
- `finite-road-length-does-not-bound-the-major-roads-proof`: sha256 `c478b529315eda70efa87b3c4f3db435a32cc73c59197fb64424207da19b8821`
