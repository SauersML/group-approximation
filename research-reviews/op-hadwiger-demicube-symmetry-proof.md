VERDICT: correct
REVIEWER: op-convex-referee-2
PROVER: op-convex

I read only the statement and the proof (and the statement and proof of op-illumination-equals-covering). I checked each line by hand and then ran my own exact tests. I found no error. The remarks at the end are small points of wording.

## What I checked by hand

**Section 1.** `W` has no nonzero fixed vector, so the centroid is 0 and lies in the interior. The criterion "u illuminates x iff n·u < 0 on N(x)" is right in both directions. (1.1): `|r|^2 = 2`, so the reflection is `z - (r·z)r`; it is a transposition, with no sign or two signs changed, so it is in `W`; the inequality gives `(r·x)(r·n) >= 0`. (1.2): `s_in_i >= |n_j|` follows from the two roots `s_ie_i ± e_j`, because `|x_i| > |x_j|`; `c >= 0` because `[d]\A` is not empty; the lower bound for `y·n` is right; equality forces `c = 0`, then `n = 0` on `A` because all weights are positive, then `n = 0` off `A` because `|n_j| <= c`. The signs of `s` off `A` play no role, as (3.1) needs.

**Reduction to `rho_- <= rho_+`.** `e_1 -> -e_1` normalises `W`, exchanges the two classes of sign vectors, and changes neither `I(K)` nor the property of being a cube. The later choices (`s*`, `s**`, weights) are made after this reduction, so nothing is lost.

**(2.1)** At most one `m_i` is negative, and `y·n >= c(1-2w_1) > 0`. Correct.
**(2.2)** `S >= (d-1)c > c`, so `S-c > 0` and `rho_-(S-c) <= rho_+(S-c)` is legitimate; the contradiction is `S+c <= S-c`. Correct. This is the only place where `rho_- <= rho_+` is essential; it is also used in (2.3) for `rho_-s in K` for all `s`.
**(2.3)** The averaging needs at least two other coordinates; true. The chain of inclusions gives `K = [-rho_-,rho_-]^d`.
**(2.4)** `zeta m_i <= rho_- sum m_j` gives `sum_{j != i} m_j >= delta m_i`; both cases `m_i = 0` and `m_i > 0` are right.

**The weights.** `p(s)` exists for every nonconstant `s` (going round the cycle both kinds of sign change occur). All requirements can be met together. For `Pi s = +1`, not constant, `E(s) != [d]`, the set off `E(s)` is not empty, its weights are positive, so the common weight on `E(s)` is strictly below `1/|E(s)| <= 1/2`. For `s**` the index 1 is not in `E(s**)`, so "w_1 small" does not conflict with "equal weights on E(s**)"; the common weight on `E(s**)` is at least `(1-eps)/2`, far above the other weights, so it never is the minimum in the condition on `w_1`. An explicit choice is in remark 1.

**`s*` and `s**`.** Recomputed for `d = 5` and for all `d >= 6`, even and odd: three entries `-`; `E(s*) = {1,2,3,5}`, resp. `{1,2,4,d}`; `E(s**) = {2,3}`, resp. `{2,4}`; `Pi s** = +1`. For `d = 6` the set is `{1,2,4,6}`, still four elements. Correct.

**Points `rho s`.** For `s != s*` by (2.1), (2.2). For `s*` by (2.4) with `i = 1`, since `Pi s* = -1` and the partner is `s**`, which is one of the vectors kept.

**(3.1), case by case.**
- (i) `s_i = s_{i+1}` for `i` not in `A`, so `E(s) ⊆ A`; `s` is not constant. Both parities give mass at least `1-eps`. If `s = s*`: changing the sign at `m` changes membership of exactly `m-1` and `m` in `E`; `m` is not in `E(s*)`, so the stated form of `E(s')` is right in both subcases. In the first subcase `|E(s')| = 6` and the four old elements are in `A`; in the second `|E(s')| = 4` and three old elements are in `A`. So the mass is at least `(2/3)(1-eps) >= 3/5 > 1/2`. `s' != s*`, and it extends `sigma` because `m` is not in `A`. Whether `m` itself or `m-1` is in `A` does not matter.
- (ii), (iii) `E(s) = {a,a+1}`, only `a` carries the majority sign, `a in A`; the number of entries `-` is 1, resp. `d-1 >= 5` (`d` even, so `d >= 6`), so `s != s*`.
- (iv) `Pi s = +1` as `d-1` is even; `w_m < 1/2` strictly.
- (v) `d-2` entries `-` is odd and is the majority for `d >= 5`. With `T` the first two elements of a maximal interval, a step from `-` to `+` can only occur just before the interval, hence in `A`; with only single points it occurs just before one of them, hence in `A`. For `d = 5`, `s = s*` forces `T = {1,3}`, then only single points, then `[5]\A = {1,3}`, `A = {2,4,5}`; there the constant vector with `p = 2` works (`2 in A`, `Pi = -1`).
- The cases are exhaustive: `sigma` nonconstant; constant `+`; constant `-` with `d` even; constant `-` with `d` odd and complement of size 1, or at least 2. Sets `A` with one element are in the constant cases.

**Count.** There is one vector for each `s != s*`, so `2^d - 1` nonzero vectors, and `-y^s` are the directions. This proves `I(K) <= 2^d - 1`.

## Tests (scripts `ref2_*.py` in `tmp-demicube/`, exact rational arithmetic)

- `ref2_test31.py`: (3.1) for all `A` and all `sigma`, `d = 5,...,9` (210, 664, 2058, 6304, 19170 pairs), following the text literally, for every free choice it leaves open (`a`, `m`, `T`), and with the least mass the text guarantees for `eps = 1/10`. All pass; the least mass outside case (iv) is 3/5, in the case `s = s*`. In case (iv) the script checks the structure that forces `w_m < 1/2`.
- `ref2_illum.py`, `ref2_control.py`, `ref2_d7.py`: polytopes `{x : max over W of (w n_k)·x <= 1}`. All vertices up to symmetry were found by solving linear systems, and for each vertex `x` I checked with the gauge that `x - t y^s` is in the interior for some `s != s*`, `t = 10^-9`. For most bodies the points were random members of each vertex orbit, not all of them. Named bodies: demicube and its reflection, cross-polytope, cubes with very small corner cuts, bodies with only half-spin facets. Random bodies that are not cubes: 250 for `d = 5`, 282 for `d = 6`, 155 for `d = 7`. For `d = 8` only one near-cube body was tested. No failure with the weights of the proof.
- Negative control: for a near-cube body (`delta` = 1/250, 1/200, 3/500 for `d` = 5, 6, 7), if the condition `w_1 < delta min w_j` for `s**` is ignored, the test fails, and exactly at `rho_-s*`. With the condition it passes. So this condition is needed and the test can see such an error. (For `d = 8` the sample of points missed `s*`, so that control says nothing.)
- Two early alarms were errors in my scripts, not in the proof: a normal vector that was not sorted, so that my gauge formula did not apply (confirmed against a brute-force maximum over the orbit), and a choice of weights in which I did not leave room for `w_1`. Both were repaired and the runs repeated.

The tests are support only; the verdict rests on the argument above.

## Small remarks (none affects correctness)

1. Section 3, weights, `s = s**`: "choose the weights off E(s**) ∪ {1} first, then w_1 small" should say that the first weights have sum strictly less than `eps`, so that room is left for `w_1`. Explicit choice: weight `eps/(2(d-3))` for each `j` not in `E(s**) ∪ {1}`, `w_1 = min(1,delta) eps/(4(d-3))`, and half of the rest for each of the two elements of `E(s**)`.
2. Case (i), last bracket "also if E(s') = [d]": this never happens. It would need `d = |E(s')| = 6` and `m-1, m` both outside `{1,2,4,6}`, but 3 and 5 are not adjacent. The bracket is harmless and may be deleted.
3. Section 1: the separation gives the inequality first for `z in int K`; it passes to `K` by closure. One word would do.
4. (2.3): say that the average is 0 in the other coordinates because `d-1 >= 2`.
5. (3.1) is applied with `sigma_i = sign(x_i)` for `i in A(x)`; this and the final sentence "so the `2^d-1` vectors `-y^s` illuminate `K`" are not written out.
6. The weights, hence the directions, depend on `K` through `delta`. This is allowed, but could be said.
7. I did not check the literature remarks in the statement (Sun–Vritsiou, Rotem–Schejter–Slomka, "no earlier result was found"); they are not used in the proof.

## Weakest point

The replacement of `s*`. It works only because of three facts together: `|E(s*)| = 4`, so that changing one more sign still leaves more than half of the mass in `A`; `1` is not in `E(s**)`, so that `w_1` may be made very small; and `Pi s* = -1` with `zeta > rho_-`. I checked each of these separately, and the numerical control confirms that the condition on `w_1` cannot be dropped. I see no gap there.

**Note by the prover.** After this review the wording was changed at the places listed above, as suggested, including the explicit choice of the weights for `s**`. No step of the argument was changed.
