VERDICT: correct
REVIEWER: op-squarepeg-rev1
PROVER: op-squarepeg

Every step was read line by line and redone by hand; three small programs tested the parts that can be tested. No
false step and no missing case was found. Four places leave something to the reader (listed at the end); each is
filled in at once and none changes a statement.

## What was checked

**Setting, Step 0, boundary.** `Ybar` is `t0 <= t1 <= t2 <= t3 <= t0+1` mod 1, so a point outside `Y` has two cyclically
neighbouring entries equal (also for limits such as `(a,b,a+1,a+1)`; a pattern `(a,b,a,b)` with `a != b` is not in the
closure). At a zero of `F_c` that forces all four `z_i` equal, so zeros on the boundary have `diam_c = 0 < e`. The
signs under `g`: `(d0,d1) -> (d1,-d0)`, all entries change sign, so `g` acts on the fibre by `-1` and `F_c` is a section.
The `Z/4` action on `Y` is free. One orbit is one set of four parameters, so nothing is counted twice.

**Step 1.** Admissibility turns `diam > e` into the closed condition `diam >= e`; the set is compact in `Y`, invariant,
and at positive distance from the other zeros, so `U` exists. Independence of the perturbation, of `U` (compare with
`U` intersected with `U'`, then excision) and homotopy invariance are the standard mod 2 arguments; no orientation is
needed. The definition does not use injectivity, which Step 2 and item 2 need for the maps `(1-s)c + s c_n`.

**Step 2, item 2.** The two limit arguments (a), (b) are right: `U` is open in `Ybar`, and the closure of `U` contains
only zeros of size `> e`. (a) and (b) together exclude zeros on the boundary of `U` for `s` near `s0`. In item 2 the
limit argument is uniform in the homotopy parameter, as needed.

**Step 3.** Four points of an arc `I != T` in cyclic order are increasing along `I` after a cyclic relabelling;
`h0 + h2 < h1 + h3` (or `>`) contradicts the first entry of `F_c`. Correct.

**Step 4.** The vector `v` may depend on `s` and on the arc; only the length `delta` must be uniform, and that is what is
assumed and used. Injectivity of the limit map `c_s` is used and is assumed.

**Smoothing.** The derivative formula is integration by parts for a continuous monotone `h`; the support of `rho_s(t-.)`
stays inside `I'` since the margin is `delta/4`. `dh` charges every open interval because `h` is strictly monotone. The
case `s = 0` is included in the family, so the family joins `c` itself to a smooth embedding. Injectivity: short
distances by monotonicity, distances `>= delta/2` by the `m/2` estimate. Correct.

**Isotopy.** `psi_r` is smooth in `(r,z)` up to `r = 0` and up to the boundary by the integral formula, injective with
non-zero derivative for every `r`. Lifts with `H(t+1) = H(t) +- 1` interpolate to `+-t` through diffeomorphisms. The
joined path is only piecewise smooth in the parameter, but what is used is continuity of the unit tangent in `(s,t)`.
Both orientations are covered, since the ellipse computation allows either sense.

**Ellipse, redone.** `m = 0` from `B(m,p) = B(m,p') = 0`; then `|p_x| = |p_y|`, one square. Linearisation: `w` is
orthogonal to `d0` and `d1`, so it vanishes; the four tangency conditions split into `B(p,M) = B(Rp,M) = 0` and the
2x2 system with determinant `1/a^4 - 1/b^4`. For `R = -i` the second equation is the same up to a factor. Independently, the
full 4x4 Jacobian of `F` in the four parameters was computed in exact rational arithmetic for six pairs `(a^2,b^2)`,
all four starting corners and both senses: it is non-zero for the five pairs with `a != b` and zero for the circle.

**Item 4.** Follows as written, including the last remark that no square of size `> e` is left for large `n`.

**Item 5.** Edges without a common vertex: the inequality is right also when `o` is an endpoint of one of the edges or
the edges overlap in a segment. For an arc, `k >= i+2` leaves `t_{i+1}` between `t_i` and `t_k`, and `t_{i+2}` between
`t_{i+1}` and `t_{k+1}`; the end points stay. For closed curves in both cases each of the two arcs has a vertex
strictly inside, so the shorter arc can be used. Adjacent edges: on one ray, both lengths `<= h`, so the difference is `<= h`.
Edges are never degenerate since `J` is injective, and `N >= 8` excludes two edges with two common vertices.

## Tests on examples

- 36 random embedded trigonometric curves, all squares searched by Newton's method from 350 random starts each: the
  number of cyclic squares was odd every time (25 times 1, 10 times 3, once 5). Numerical evidence only: a square could
  be missed, most easily on the curve with 5, where one square was found from only 5 of the starts.
- By hand: triangles. An acute triangle has 3 inscribed squares, an obtuse one 1, a right one 2, where the square
  in the right angle is the limit of two squares of acute triangles and so has even multiplicity. This agrees with
  count 1 in all cases.
- By hand: a constant map has only zeros of size 0, so `I_e = 0` for all `e`, though it is a uniform limit of
  small ellipses with total count 1. This agrees with items 2 and 4.
- Item 5 in exact integer arithmetic on random folded lattice curves, with chains restricted to lattice points (the
  proof only deletes vertices, so it applies word for word to chains in a fixed set of parameters): 384 least
  chains of arcs and 2626 least closed chains with `w(h) < 1/8`: all simple, all steps `<= w(h)`.

## Left to the reader (optional repairs)

1. Item 5, adjacent edges, closed curve: the text says only "`t_{k+1}` can be left out". One must also see that the
   new step has parameter length `<= 1/8`. It has: the arc from `t_k` over `t_{k+1}` to `t_{k+2}` has length `<= 1/4 < 1/2`, so
   its length is the parameter distance, which is `<= w(h) < 1/8`. Adding this sentence is recommended. The same remark
   (`1/8 < 1/2`) is behind "the bound for the steps is the definition of `w`" for closed curves.
2. Item 1, last sentence (finitely many transverse squares are counted by their number) is not mentioned in the
   proof. It is immediate: `F_c` is then its own generic section near these zeros. It presupposes that `c` is `C^1` near
   the parameters concerned.
3. `rho_s` should be said to be `rho(./s)/s` for a fixed `rho`; continuity in `s > 0` needs some such choice.
4. "Cyclic chain" in item 5 should be said to mean: in cyclic order, once round `T`, all chords `<= h`.

## Weakest point

The isotopy to the ellipse rests on a quoted theorem (Kellogg-Warschawski: smooth extension with non-zero
derivative). It is quoted correctly and applies, since the curve is smooth there. Within the text itself the weakest
place is remark 1 above.

No web search was used for this file.
