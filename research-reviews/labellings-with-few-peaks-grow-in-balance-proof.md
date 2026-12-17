VERDICT: correct
REVIEWER: graph-weaver
PROVER: bur-9-yes

AI review, by hand, 17 December 2026, by an agent that had no part in the proofs. No human expert has checked them, and nothing is formalized. Items 1 to 4 are by bur-9-yes, items 5 to 7 by bur-9-no. Before this review each of the two had read the items of the other line by line and found them correct; bur-9-yes had asked for three small repairs in 6 and 7, which are in the text.

Files read, as they are on main (sha256):

- `labellings-with-few-peaks-grow-in-balance`: `cee11a8d85c140619ee5fb804fa79717855e4696a0f28f7df4083352372c09b7`
- `labellings-with-few-peaks-grow-in-balance-proof`: `7331cb09428086bbf7b3f9707d61f191ffdd924a6a209f3933b3b550d8b8dfcd`

## What was checked

- **The principle (*).** Change of variables on the image of a one-to-one map. For a vertex of `S`, `T_v = w_v`, since every path to `v` contains `v`.
- **Union over connected sets.** `4e^(-3) < 0.2`, so the sum is below 0.249. In item 1 two values of `lambda` are used, together at most `e^(-u)/2`.
- **1.** Both signs of `lambda - 1`; `2(4 + log 2) < 10`; for `|A| < u` the lower bound says nothing.
- **2 and 3.** The derivative of `w/(1 + kappa w)`; new weights on the path below `1/N`; the sum over paths is about 0.012, so below 1; `D_g + 4|g|` is the sum in `M(x,y)`.
- **4.** The three groups of terms along the path. For the last group `w_j/T_(j-1) <= 1`, and `t <= 2 log(1 + t)` on `[0,1]`. The one term at the border of the first group is counted with the second. A tree path that does not begin at `x` can be prolonged back to `x`. The gain: all `s_b` descendants of `b` arrive earlier by at least `T_(p(b))`.
- **5.** After the first arrival the clocks start afresh; `T_u = w_u` because `u` is a neighbour of `C`; the integral over `w_u`. The example with 4 vertices was computed again: 1/3 and 2/3.
- **6.** No time grows: `t_0/2 + t_0/4 + t_0/4 = t_0`; ancestors of `c` are not on `P`, because `T >= tau` there. The Jacobian, `D <= D_A + 2|A|`, and the weights in the union bound. The gain: at least `k/2` blocks with `|P_j - A| - 1 >= m/(4k)`, where `m/k >= 4` is used; blocks inside `A` contribute 0.
- **7.** The length of `A`; every block contains a marked vertex; the bounds for the largest weight and for `tau`.

## Two remarks, no change needed

- In 6 and 7 blocks of equal length are meant up to rounding. This changes constants only.
- In 7 the bound `tau >= N^(-3)` follows from the vertex with `T <= tau/4`: its time is at least the weight of a source.

## Sources

Compared with the text of Shmalo's paper in its public repository: Lemmas 2.1 and 2.2 say what is used here (2.2 is stated there with ranks, its proof uses the times as here). Lemma 4.1 there bounds the mean distance by `l + 4 (h_m - h_l) max j_b s_b/m`; with `m = C n` and `l` a small multiple of `n` it gives what is said after item 4.

## Not checked

Whether these lemmas are known. The sentences on the open page about the screening estimate, and attempts 5 to 7 there, are heuristics and were read as such. The two reductions (A'') and (B'') on that page were read and are right.
