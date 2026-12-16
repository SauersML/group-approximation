---
rg: 2
id: loop-opens-in-two-sheets-iff-empty-regions-are-even
kind: claim
title: "A tightly drawn loop on a surface comes apart in a covering with two sheets exactly when every region without a puncture has an even number of corners; a spiral needs one sheet more than the larger of its two end gaps"
---

**Setting.** `S` is an oriented surface of finite type with negative Euler characteristic, `a` a closed curve on `S` that is not homotopic to a point or to a proper power, drawn with finitely many crossings, at least one, and no triple points. The *regions* are the components of `S - a`. A region is *empty* if it contains no puncture of `S`. A *corner* of a region is one of the four angles at a crossing; a region can have two corners at the same crossing, and then both count. We say that `a` *comes apart in `d` sheets* if some connected covering of `S` with `d` sheets contains a closed lift of `a` (as long as `a` itself) that is homotopic to a curve without crossings. `D(a)` is the least such `d`. By a theorem of Scott it is finite.

The curve is drawn *tightly* if no curve homotopic to it has fewer crossings.

**Theorem.**

1. *(Two sheets.)* If every empty region has an even number of corners, then `a` comes apart in two sheets. If `a` is drawn tightly, the converse holds: `D(a) = 2` if and only if every empty region has an even number of corners. In particular two sheets are enough for every curve with a puncture in each region, however many crossings it has.
2. *(Three sheets.)* If all empty regions are discs with at least two corners, and on the other side of each side of an empty region there is a region with a puncture, then `D(a) <= 3`.
3. *(Depth.)* Let `S` have a puncture, let `a` be drawn tightly, and let all empty regions be discs. Let the *depth* `h` be the least number such that from each region one reaches a region with a puncture by crossing at most `h` sides. Then `D(a) <= 2 + 4h`.
4. *(Spirals.)* Take a spiral with `m >= 2` turns in the plane whose inner end is joined to the outer end by a straight segment. It has `m-1` crossings and `m+1` regions, the rings, with the winding numbers `0, 1, ..., m`. Let `S` be the sphere without finitely many points, at least one of them in ring 0, one in ring `m` and one in between, and none on the curve. Let `0 = w_0 < w_1 < ... < w_k = m` be the rings that contain points. Then the spiral is drawn tightly, and

       D(a) = 1 + max(w_1 - w_0, w_k - w_(k-1)).

   If there are no points between ring 0 and ring `m`, the curve is the `m`-th power of a simple curve, and it needs `m` sheets.
5. *(A loop inside a loop can be harder to open.)* Let `m >= 4`, and let the spiral with `m` turns have points exactly in the rings 0, 1, `m-1` and `m`. It comes apart in two sheets. The loop that consists of its first `m-1` turns, closed at the outermost crossing, needs `m-1` sheets.
6. *(A family on closed surfaces.)* Let `S` be closed, `x` a simple closed curve that separates `S` into two parts of positive genus, and `y` a simple closed curve disjoint from `x` and not homotopic to it or to a point. Join them by a simple arc that meets them only at its ends. Let `a = x^n y`, `n >= 1`, be the curve that runs `n` times along `x` and once along `y`, where `y` has the direction for which this curve, drawn tightly near `x`, `y` and the arc, has `n` crossings. (For the other direction it has `n-1`.) Then `D(a) = n+1` for even `n` and `n+2` for odd `n`.

**In words.** *How many sheets open a spiral?* If each ring holds a point: two, for every number of turns. There is no growth at all. Empty rings in the middle cost nothing. Only empty rings at the two ends cost sheets, one each, and of the two ends only the worse one counts. The reason is visible in the corners: from three turns on, a ring in the middle has four corners, and the ring next to the outer or the inner end has three.

**Examples.** A spiral with `m` turns and points only in the rings 0, 1 and `m` needs `m` sheets. This is the curve `a b^(m-1)` on the sphere without three points, for which Gaster found the lower bound `m` and stated equality. With points in the rings 0, 1, `m-1` and `m` two sheets are enough.

**What is known.** Scott, *Subgroups of surface groups are almost geometric*: `D(a)` is finite. Patel gave a bound that is linear in the length of a geodesic. Gaster, https://arxiv.org/abs/1501.00295, found curves that need at least one sheet more than they have crossings. Upper bounds that are linear in the number of crossings: Aougab, Gaster, Patel and Sapir, https://arxiv.org/abs/1603.06303v1; Neumann-Coto and Robles Arenas, https://arxiv.org/abs/1712.06671v2. The last paper proves `D(a) < 5 n(a)` (Theorem 11), and `D(a) <= n(a)` if `S` is a sphere with punctures (Proposition 8). Here `n(a)` is the least number of times that `a` crosses a fundamental region, and it is at most the number of crossings plus 1. So on a sphere with punctures `D(a)` is at most the number of crossings plus 1. That two sheets are enough for some curves with many crossings is also in their paper, and in Das and Kabiraj, https://arxiv.org/abs/2404.07627v3. On a sphere item 3 is not better in the number of crossings; its bound is a constant for curves of bounded depth, for which `n(a)` can be as large as one likes.

Two remarks in the paper of Neumann-Coto and Robles Arenas are settled here. The introduction asks whether `D(a') <= D(a)` for every loop `a'` that is a part of a curve `a` drawn tightly. By item 5 the answer is no, and `D(a')` is not bounded by any function of `D(a)`. For a curve formed by `x^n` and `y` with `x` separating and `n(a) = n+1`, the paper says "we believe, but cannot prove, that d(a) = 2n - 1". On closed surfaces item 6 gives exactly this value for `n = 2` and `n = 3`, and a smaller one from `n = 4` on; for `n = 4` it is 5 and not 7. (If `y` has the other direction, the curve is `x^(n-1) z`, where `z` is the third boundary curve of the neighbourhood of `x`, `y` and the arc. As `x` separates, `z` is not homotopic to `x`. So for `n >= 2` item 6 applies with `n-1` and `z`, and the number is at most `n+1`.)

We found no earlier version of items 1, 2, 4 and 5 (four web searches on 2026-12-16, topic words: closed curves, simple lifts, finite covers, degree, double cover, complementary regions; and the papers above, some of them read only in part). No claim of priority.

**Trust.** Existence of tight drawings with the usual properties (geodesics); every even permutation is a commutator of two permutations (Ore); the classification of surfaces.

## Attempts

**One sheet more for each empty region?** In all examples above with at least one puncture `D(a)` is at most the number of empty regions plus 2. We could not prove this in general. On a sphere at least three regions contain points, since `a` is not a proper power, so this would sharpen the known bound "crossings plus 1", and most of all when many regions contain points. The proof of item 3 counts lifts of empty regions; it loses a factor 4, because all four corners at a crossing are counted.

**By computer.** `research/artifacts/least-sheets-for-a-loop.py` finds the crossings of a loop from its word (linked pairs, after Cohen and Lustig) and the least number of sheets by a search through all gluings. It agrees with item 4, crossings and sheets, in all 103 cases with at most 7 turns, at most 6 rings with points and gaps of at most 4. It also tests the question above on the sphere without four points, for all loops with a word of length at most 8 whose winding numbers around the four points are pairwise different (10338 loops; then the points lie in four different regions). No loop needs more than the number of empty regions plus 2, and 528 of them need exactly this number.
