VERDICT: correct
REVIEWER: op-squarepeg-rev2
PROVER: op-squarepeg

Scope: the statement and every step of the proof, read line by line. `op-squarepeg-mod2-count-lemma` is taken as
proved; I only checked that what is quoted from it (items 1-5, and Step 3 of its proof) is what is used. I found no
gap. The remarks at the end are small wording points; none affects the verdict.

## What was checked, by hand

**Step 0.** `S_{j'} = S_j^{-1}` with `j = j'` gives `S_j^2 = 1` on the plane, so the ratio is 1 and `S_j` is a half turn
or a reflection (the identity is excluded). An increasing involution of an arc is the identity, so `S_j` reverses the
arc and has one fixed point on it. A reflection whose axis contains part of the arc is impossible: a reversing
involution fixes only one point, and an arc lying wholly in the axis is excluded by the hypothesis "not the identity
on `J(G_j)`". That hypothesis is needed for the proof, and it is the one stated. The new parametrisation is a
homeomorphism of each arc fixing its ends, so the wild set only moves by a homeomorphism and stays in the interiors.
Ratios different from 1 between two arcs do no harm: `f_j` is affine with any slope. The arcs `G_j` are disjoint, so an
end of one is not in the interior of another, and hence not in `B`.

**Step 1, pairs.** The image polygon has vertices `S_j(c(t_k)) = c(f_j(t_k))`, is simple because `S_j` is a similarity,
and its steps tend to 0 with those of the first arc. Ends of arcs are vertices of both adjacent pieces.

**Step 1, half turn.** `s_r > 0`, `|c(s_r)| = r`, `|c| > r` after `s_r`, `s_r -> 0`. First edge against `[v_k, v_{k+1}]`, `k >= 1`:
`|v_k| + |v_0 - v_{k+1}| <= r + h` and `|v_k| > r` give a chord `< h` that skips at least one vertex. First edge against
`[v_0, v_1]`: an overlap would force `|v_1| < r`. This uses `h < r` only. Polygon against its negative: `c([s_r,1])` is
compact and disjoint from `[0,-p]` and from `c([-1,-s_r])`; the edges stay within `h` of it, so `h` below half the
distance suffices. `r` is fixed first and `h` afterwards, as the text says.

**Step 1, reflection.** Points off the centre are off the axis, so `u` has one sign on `(0,1]`. All later vertices have
`u > r`, so the polygon after `p` meets `u <= r` only in `p`; simplicity needs no condition on `h`.

**Property (c).** Half turn: equal midpoints give `p' = q`, against injectivity. Reflection: equal midpoints give
`u(p') = u(q) = k`; the side `[Sp',p']` is horizontal of length `2k`, so `[p',q]` is vertical of length `2k`. If `a < s_r`, then
`u(p') < r` forces `b = a`; so `a, b >= s_r` and `k >= r`. The limit `h -> 0` at fixed `r` keeps `k >= r > 0`, hence `a != b`, and gives
a genuine cyclic square of `J`. The limit may have `b = 1`; then `-1` and `1` are still different parameters, as `G_j` is a
proper arc. So it is excluded by the assumption on `J`. Order of choice again `r`, then `h`.

**Uniform convergence.** Steps tend to 0, and on `[-s_r,s_r]` both `c` and `c_n` are close to `x_j`.

**Property (b).** Every vertex of every piece, also on image arcs and also `0 = c(0)`, `p = c(s_r)`, is a value of `c` at the
same parameter, and `c_n` is affine between vertices. So monotonicity of `c.v` on `(y-3d,y+3d)` passes to `c_n.v` on
`(y-d,y+d)` as soon as the steps are `< d`. This works across the common end of two pieces, where it is needed.

**Simplicity of the whole polygon.** The pieces are finitely many, so a failure for infinitely many `n` leads to one
common end `y` of two pieces, where (b) makes `c_n` injective. The case of two pieces with two common ends (`m = 1`) is
covered. A simple closed polygon is locally monotone: `(u+u').u = 1 + u.u' > 0`.

**Step 2.** Sizes tend to 0 and `c` is injective, so the four parameters tend to one point `y`. If `y` is in the interior of
some `G_j`, all four are there. Otherwise (b) and Step 3 of the lemma exclude the square. The sets `Z_j` are open in the
compact set `Z`, finite in number, disjoint, and cover it; so they are compact and the count is additive.

**Step 3, transformation of `F`.** Translations cancel in all entries. Increasing `f_j`: `(A F_1, k^2 F_2, k^2 F_3)`.
Decreasing: `z_i' = S z_{3-i}`, so `d0' = -A d1`, `d1' = -A d0`, giving `(-A F_1, -k^2 F_2, k^2 F_3)`. Both hold for orientation
preserving and reversing `A`, since only `|Az| = k|z|` and `Az.Aw = k^2 z.w` are used. A mod 2 count does not see the signs
of `L` or of the base map, so `m_j = m_{j'}`.

**Step 3, free involution.** `W_j` maps homeomorphically onto an open set of `Y/(Z/4)`, so the count of `Z_j` can be done on
`W_j` with values in `R^4`. The fixed points of `s` are exactly the `(-b,-a,a,b)`, and by (c) none is a zero. `Z_j` is compact and
`s`-invariant, so `V` exists. `F o s = L o F`, `L^2 = 1`, so `F` descends to a section over the manifold `V/s`. It has no zero on the
boundary, so a small transverse perturbation has `q` zeros and lifts to `2q`. Orientability is not needed mod 2.

## Attempts to break it

- Arc mapped to itself: only half turn and reflection occur; both are treated.
- Positive area, infinite length: never used. Only continuity and injectivity of `c` enter.
- Wild points accumulating at an end of `G_j`: excluded, as `B` is closed and in the union of the open interiors.
- A tiny similar copy `W'` of a wild arc `W` put into a tame part of a `J` without cyclic squares: the statement then
  gives a cyclic square of the new curve that lies neither in `W` nor in `W'`, so it has a corner on or near `W'` and is
  not a square of `J`. No conflict with what is open.
- `m = 0`: the sum over `j` is empty, so `0 = 1` is the contradiction; it is item 3 of the lemma.

Small computations (exact up to rounding, supporting only, not part of the argument):

- the two formulas for `F` on 4000 random similarities of both kinds: no failure;
- 600 random simple closed polygons with a half-turn symmetric subarc and 600 with a reflection symmetric subarc, all
  cyclic squares enumerated: total count odd in all 1200. Inside the symmetric arc the number of squares, not counting
  those of type `(-b,-a,a,b)`, was even in all 1200, and none of that type occurred for half turns. For reflections that
  type does occur, so property (c) is a real condition there and has to be arranged, as the proof does;
- the half-turn construction on sampled spirals with non-monotone distance from the centre, for `h/r` from 0.95 to
  0.1 where the sampling allowed: all polygons simple, also together with their negatives. (A first test curve was
  discarded because it was not disjoint from its negative, so it did not satisfy the hypotheses.)

## Weakest point

The passage from `J` to `c_n` in the reflection case, property (c). It is the only place where symmetric squares could
spoil the parity, and it is excluded only by using once more that `J` has no cyclic square, with `r` fixed before `h`. It
holds as written. Outside this proof, everything rests on the total count 1 with size cut-off (item 4 of the lemma),
which is refereed separately.

## Optional wording, not needed for correctness

1. Step 1, line 27: for `m = 0` there are no ends to cut `T`. One could say "for `m = 0` this is item 3 of the lemma; let
   `m >= 1`".
2. Step 0, line 16: say that `f_j` is the increasing or the decreasing affine map according to whether `S_j` keeps or
   reverses the direction of the arc.
3. Step 1, lines 32 and 46: "small `r`" includes `r < |c(1)|`, respectively `r < u(c(1))`.
4. Step 1, line 59: "increasing" is after replacing `v` by `-v` if necessary. Avoiding the points `x_j` is harmless but
   unnecessary, since `0` and `p` are values of `c` at the right parameters.
5. The arcs `G_j` are meant to be non-degenerate; one-point arcs can be dropped.
