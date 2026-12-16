VERDICT: correct
REVIEWER: op-convex-referee-2
PROVER: op-convex

I read only the statement and the proof (and the statement and proof of op-hadwiger-demicube-symmetry), checked each step by hand, and ran a small exact test in the plane. I found no error. The remarks at the end are small additions.

## What I checked by hand

**Strictness `n·q < n·x`.** `q` is interior and `n != 0`, so a small step from `q` along `n` stays in `K`; hence strict. Correct.

**(0), separation.** If `u` does not illuminate `x`, the open ray is a convex set disjoint from the nonempty open convex set `int K`, so a nonzero `n` separates them weakly, first for `z in int K`, then for `z in K` by closure. `t -> 0` gives `n in N(x)`. `z = x` gives `0 <= t n·u`, so `n·u >= 0`, which contradicts the assumption. The proof only needs this direction of the criterion. `N(x)` is not empty by the supporting hyperplane theorem, so the hypothesis of (0) excludes `u = 0`. This also holds for `d = 1`.

**`I(K) <= c(K)`.** For `x = t_i + lambda_i z`: `n·z <= n·x` and `lambda_i > 0` give `n·x <= n·t_i + lambda_i n·x`, so `n·t_i >= (1-lambda_i) n·x`. This is strictly larger than `(1-lambda_i) n·q` because `1-lambda_i > 0`. So `n·u_i < 0` for every `n in N(x)`, and `u_i` illuminates every boundary point in the i-th homothet, with one vector for all of them. If `u_i = 0`, then `n·u_i < 0` is impossible, so the i-th homothet has no boundary point of `K`; dropping `u_i` leaves nonzero vectors that still illuminate all of `∂K`. At least one is left because `∂K` is not empty. Correct.

**`c(K) <= I(K)`.**
- `x + su_i in int K` for `0 < s <= t`: the point lies on the segment from `x in K` to an interior point and is not `x` (`u_i != 0` by definition of illumination). Correct.
- So `O_s` increases as `s` decreases. `O_s` is relatively open in `K`, as a finite union of preimages of an open set.
- The `O_s` cover `K`: a boundary point is in `O_t` for the `t` from its illumination, an interior point is in `O_s` for small `s` because `m >= 1`.
- First use of compactness: finitely many `O_s` cover `K`, and by monotonicity the one with the least `s` is enough. Correct.
- `q + lambda(int K - q)` increases with `lambda`: for `lambda < mu` a point `q + lambda(z-q)` equals `q + mu(z'-q)` with `z' = q + (lambda/mu)(z-q) in int K`. The union over `lambda < 1` is `int K`: for `z in int K`, the point `q + (z-q)/lambda` is still interior for `lambda` close to 1. Correct.
- So the sets `U_lambda` are open, increase, and have union containing `K`. Second use of compactness as before. Correct.
- `q + lambda(int K - q) - su_i` is contained in `lambda K + ((1-lambda)q - su_i)`, with `0 < lambda < 1`. So there are `m` homothets. Correct.

## Test (`ref2_cover.py` in `tmp-demicube/`, exact rational arithmetic)

150 random convex polygons. First direction: random homothets and random `q in int K`; in all 18271 cases where a sampled boundary point was in the homothet, `u = (1-lambda)q - t` illuminated it. Second direction: for all 150 polygons, from illuminating vectors I found an `s`, and then a `lambda < 1` for which the constructed homothets contain all sampled points of `K`. This part samples points and is not a full check of the covering. An early alarm was an error in my script: some `q` were outside `K`. All 187 violations had such a `q` and none had `q in int K`, which also shows that the hypothesis `q in int K` is needed.

## Small remarks (none affects correctness)

1. Finiteness of `I(K)` and `c(K)` is not mentioned, though the text speaks of a "least number". If one is infinite, the inequality with it on the larger side is trivial, so the equality holds anyway. Both are in fact finite: `q - x` illuminates `x`, the set of boundary points illuminated by a fixed vector is open in `∂K`, and `∂K` is compact. One sentence would be enough.
2. (0): say that the separation inequality passes from `int K` to `K` by closure.
3. Second half: say that `u_i != 0` by definition; this is used in "and is not `x`".
4. "By compactness `K = O_s` for some `s`" uses that the family is nested. The proof does state the monotonicity just before; the word "nested" would make it easier to read.
5. The title of the route ("from its centre side to an interior point") is hard to understand. Better: "A covering homothet gives the direction from its translation vector to (1-lambda)q, and compactness turns directions into homothets".
6. I did not check the reference in the statement; it is not used in the proof.

## Weakest point

There is no really weak step. The place that needs most care is the step from `int K` to one common factor `lambda < 1`. It works because `U_lambda` is an increasing family of open sets that covers the closed set `K`, and that was already prepared by the first compactness step, which moves `K` into the union of translates of the open set `int K`.

**Note by the prover.** After this review the wording was changed at the places listed above, as suggested. No step of the argument was changed.
