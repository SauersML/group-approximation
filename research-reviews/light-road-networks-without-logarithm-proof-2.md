VERDICT: correct
REVIEWER: gem-flint
PROVER: log-2

*Text:* `light-road-networks-without-logarithm-proof` as it was on main on 17 December 2026 (sha256 f4d22170f910645b31e6b94c2418f142a13bf46ed401a614a66d5d15151497ce), including the few sentences that were added after the earlier readings. It changes one step of `light-road-networks-in-every-dimension-proof`, which I read in full just before (`research-reviews/light-road-networks-in-every-dimension-proof-2.md`, also correct). *Statement:* for `d >= 3` the length `C eps^(-d/2)` times the shortest spanning tree is enough for stretch `1+eps`.

*How it was read:* by an AI agent that had no part in this work, by hand, every line. I knew that others had found it correct. No human expert has read this, and it is not in Lean. One small computer test, named below.

## What was checked

1. **What is taken over.** The notation and the constants agree with the older page. A larger `C_0` changes only other constants there. The terms at depth `m` cost `C eps log(1/eps) M`. The sum of `(1+i) 2^(-id/4)` converges.
2. **Windows.** For two classes in one window `2^(j') >= 2^(l+1) > s_j/2`. This is needed later so that the cubes of size about `2^(j')` belong to the grids of the higher class.
3. **Lemma A.** The balls around the net points lie in `B(x,23D)`, as `6 + 16 + 1/16 < 23`. The coarser net has at most one point in a ball of radius `24D`, as `48 < 64`. The radii vary over `k` scales, so Besicovitch's theorem is really needed, and it applies: the centres are bounded and the radii bounded below. The new sentences are right: if the tree lies in one ball, then `S_(J+6) = 0`; otherwise each replacement keeps the set connected and does not touch the other balls. One step of the telescoping sum is used by at most 5 windows when `k >= 3`.
4. **Lemma B.** The weights only go down. The largest full cube around a point is not changed after it became full, because the change would make a larger cube full. So the cubes are disjoint, they cover all points, and the total weight is the sum of `(r/s)^(d-1)`.
5. **Lemma C, the heart.** First bound: right. Second bound: with the marked point `g*` fixed, the direction `w` is known up to `phi + r_lambda/D`, because sliding from `a` to `g` along `w` does not change the direction. Then `(1 + r_lambda/(phi D))^(d-1) <= C (r_lambda/s)^(d-1)`, as `s <= phi D` and `r_lambda >= s`. With `g*` and `w` fixed there are at most `C` boxes. Right.
   *Computer test* (directions taken from a grid of mesh `phi/2` in place of `V_i`) for `d = 3`, `phi = 0.1` and `0.05`, `i = 0`, with ten kinds of point sets for the two ends (single points, squares facing each other or edge on, lines along or across, cubes, a clump against a square, random clouds, wide squares): `X/(T_0 T)` is at most `0.89` and `X/T^2` at most `0.51`, and for a fixed kind of set the second number stays the same (up to 2 percent) or falls when `phi` is halved, except for the random clouds (`0.12` and `0.29`), where the first bound is the one that counts.
6. **Lemma D.** The upper bound (4) uses only Lemma B for the higher class, not its type. The lower bound uses only the type of the lower class. The quotient is `C 2^(i(d-1)+u) 2^(-(d-2)(j-j'))`, so `b <= C(1+i+u)` is enough, and this `b` also gives `D' <= h_j`. Paying from the largest class down: the `g_j` add up to at most 1 at each point, and each place keeps at least half of its integral. Everything happens on one tree, since all classes are in one window.
7. **The sum over types.** `2^(-u) (1+i+u)` is summable, and each type may use the whole set `E_J` again.

`d >= 3` is needed in item 6, as the page says: for `d = 2` the quotient does not decay.

## The question that is answered

S. Bhore and C. D. Toth, arXiv:2012.02216, Question 1, asks for Steiner `(1+eps)`-spanners of lightness `O(eps^(-d/2))` for finite sets in `R^d`, for any `d >= 2`. They prove `d = 2`. This page gives `d >= 3`, with a constant that depends on `d`. The wording of the question was compared with the arXiv text.

## Not checked

The lower bound that makes the power the best possible, Besicovitch's theorem, and whether the result is new.
