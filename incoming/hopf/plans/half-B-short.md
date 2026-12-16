# A complex that dominates itself by a non-equivalence, in the form Lean needs

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

*ga-logic, 16 December 2026, for fm-hopf. This replaces Sections 4.1 and 4.2 of `lean-road.md`. It is new and nobody else has read it. It proves half (B), a kernel beyond `pi_1`, not the kernel on `pi_1` that `Statement.lean` asks for. See the end for half (A).*

**What is gained.** No homology, no Hurewicz, no simplicial approximation, no mapping cone equivalences, no handle slides, no signs. The one hard step (the sphere is not null-homotopic) becomes a parity count on a fine grid, and its only analysis is uniform continuity on a cube.

## 1. The input: two finite sets

Take `p = 2`. An element of `F_2[G]` is a finite subset of `G`. So the input is: a group `G` and finite sets `A, B` in `G` such that

- `N(x) = #{(a, b) in A x B : ab = x}` is odd for `x = 1` and even for `x != 1`   (this is `uv = 1`);
- the same fails for the products `ba`   (this is `vu != 1`).

Source: OpenAI, 4 October 2026; also Mghirbi and Douglas, arXiv:2611.04599, who report a Lean proof for every prime. I have not checked its licence or its Mathlib version. Until it is connected: a visible hypothesis.

## 2. The complex `X`

- `K`: one vertex `x0`, one loop `g_c` for each `c` in the disjoint union of `A` and `B`, and 2-cells that make `g_a g_b ~ g_a' g_b'` whenever `ab = a'b'`, and `g_a g_b ~ 1` if `ab = 1`. Let `K~ -> K` be the covering with group `G` in which the lift of `g_c` from `e0` ends in `c e0`. (`pi_1(K)` need not be `G`.)
- `Z = RP^2` with a whisker: an interval glued to `y0` in `RP^2`; the base point is its free end.
- `M = S^2 smash Z = I x I x Z / (d(I x I) x Z + I x I x base)`. Points are written `[t1, t2, z]`.
- **`X = K v M`**, a finite complex of dimension 4. `i: M -> X` is the inclusion.

`[M, X]` (pointed homotopy classes) is an abelian group: add in the direction `t1`; Eckmann-Hilton with `t2`. A loop `g` in `K` acts: `g.a` is `a` on an inner box of `I x I x Z`, and runs along `g` between the box and the collapsed part. This uses the whisker. The laws needed are `g.(h.a) = (gh).a`, `g.(a + a') = g.a + g.a'`, and that `g.a` depends only on the class of `g`.

**(2.1)** *`4a = 0` for every `a` in `[M, X]`.* (`2a = 0` is false in general for `p = 2`. That is why the next section uses `VUV` and not `V`.)

- Let `j: S^3 = S^2 smash S^1 -> M` come from the loop `RP^1` in `Z`. The loop run twice bounds the disc of `RP^2`. So `2(a j) = 0`, where the sum is taken in the direction of the loop. The direction of the sum does not matter in `pi_3`. So `2a` is null-homotopic on `S^2 smash RP^1`.
- By homotopy extension `2a = a' q`, with `q: M -> S^4` the quotient by `S^2 smash RP^1` (and the whisker), and `a'` in `pi_4(X)`. So `4a = (2a') q`. Write `RP^2/RP^1` as the unit disc in polar coordinates `(R, phi)` modulo the boundary and the ray `phi = 0`, and take the sum in the direction `phi`. Then `4a` is `a'` after `(R, phi) -> (R, 2 phi)`, and `((1-T)R, 2 phi)`, `0 <= T <= 1`, contracts this. It is well defined on `RP^2`, since `phi` and `phi + pi` have the same double.

## 3. The two maps

Both are the identity on `K`. On `M`:

    s = sum over a in A of  g_a . i ,          r = sum over (b, a, b') in B x A x B of  (g_b g_a g_b') . i .

**(3.1)** *`r s` is homotopic to the identity, relative to `K`.* As `r` is the identity on `K`, `r s i = sum g_a.(r i) = sum over (a, b, a', b') of (g_a g_b)(g_a' g_b') . i`. By the 2-cells of `K` the class of `g_a g_b` depends only on `x = ab`; call it `[x]`, with `[1] = 1`. In the semiring `N[pi_1 K]` the sum of all `g_a g_b` is `1 + 2W`, with `W` a sum with coefficients `>= 0`. Its square is `1 + 4(W + W^2)`. By (2.1) `r s i = i`. No inverse and no sign occurs.

**(3.2)** `s r i = sum over (b, a, b', a') of (g_b g_a g_b' g_a') . i`. Modulo 2 and in `G` this is `(vu)^2 = v(uv)u = vu`.

## 4. The count

Let `f: I^3 -> X` send the boundary to `x0`. Let `rho: X -> K` send `M` to `x0`, and let `f~: I^3 -> K~` be the lift of `rho f` that is `e0` on the boundary.

**The function `c` on four points of `X`** (no continuity). For `z` in `RP^2` let `sec(z)` be one of its two lifts to the sphere, with `sec(z).y0 > 0` if `z` is in `B0 = {|z.y0| > 1/sqrt 2}`. Count the whisker as the point `y0`. Let `w(z, z') = 1` if `sec(z).sec(z') < 0`, else 0. In `M` minus `x0` put

    N2 = {t2 >= 2/3},   N1 = {1/3 < t2 < 2/3, t1 >= 2/3},   C = {1/3 < t1, t2 < 2/3}.

`c(x0', x1', x2', x3') = 1` if exactly one of the four points is in `N2`, exactly one in `N1`, and the other two are in `C` with `w = 1`. Otherwise `c = 0`.

**(4.1)** *`X` is covered by open sets `U` such that the sum of `c` over the five 4-tuples in a 5-tuple of points of `U` is always even.*

- `U0 = K + {t1 < 1/3 or t1 > 2/3 or t2 < 1/3 or t2 > 2/3 or z in B0 or in the whisker}`, a neighbourhood of `K`. Here `c = 0`, since two points of `C` in `U0` have `z` in `B0` or in the whisker, so `w = 0`.
- Around every other point: an open square of side `1/3` in `(t1, t2)`, times a cap of `RP^2` of angle less than 45 degrees that misses `y0`. In the cap `w(z, z') = e(z) + e(z')` with a sign `e`, so the sum of `w` over the three pairs of a triple is 0. The square does not meet both `t1 <= 1/3` and `t1 >= 2/3`, and the same for `t2`. Then use twice: *if `k` has even sums, so has the function "exactly one point is in `N`, no point is outside `N` and the middle, and `k = 1` on the others".* (No point in `N`: all terms are 0. One: remove it, 0; remove another, an even sum of `k`. Two: remove one or the other, the same term twice. Three or more: 0.)

**The count.** Take the grid of width `1/n`. For a cube with lowest corner `q` and an order `P` of the three directions let `q = p0, p1, p2, p3` be the path along the edges in this order. Put

    Count(f) = sum over q and P of  th(q) c(f p0, f p1, f p2, f p3)   in F_2[G],

where `f~(q) = th(q) e0` if `f(q)` is in `M`.

**(4.2) Homotopy.** *Let `F: S^3 x I -> X` be a homotopy from `f0` to `f1`, free, not pointed. Then `Count(f0) = g Count(f1)` for some `g` in `G`, if the grid is fine enough for `F`.*
Read `F` as a map of `I^4` that depends only on `T` on the sides, and lift `rho F` to `F~`. Take the grid so fine that each cube goes into one `U` of (4.1). In a cube that goes into a `U` other than `U0`, `F~` is constant, because its values lie in the fibre over `x0`. So for every 5-tuple of corners of one cube the sum of the five terms `th(p0) c(...)` is 0. Add this up over all cubes and all 24 orders, along the path `p0, ..., p4`:

- leaving out `p1`, `p2` or `p3`: the orders that differ by exchanging two neighbouring steps give the same term, so these cancel in pairs;
- leaving out `p0` or `p4`: this is the count over the upper or the lower face of the cube in the first or the last direction. Faces inside cancel in pairs.

What is left is the count over the boundary of `I^4`. On a side four corners of a path take at most two values, and `c = 1` needs a point in `N2`, one in `N1` and one in `C`. So the sides give 0. The ends give `Count(f0)` and `g Count(f1)`, with `F~ = g e0` on the boundary of `I^3` at `T = 1`.

**(4.3) Value.** *Let `f = (sum over j of g_j . i)` after `j: S^3 -> M`, with loops `g_j` that lift to paths from `e0` to `h_j e0`. Then `Count(f) = sum of h_j`, for every fine grid.*
The map is explicit: strips in `t1`, in each strip a box, in the box `[t1', t2', z]` with `t1', t2'` nondecreasing and `z` on the half circle from `y0` to `-y0`. Exactly one point of a path in `N2` means that it is the last one, so the last step is in direction `t2`. Exactly one of the others in `N1` means that the step before is in direction `t1`. So only the order (third coordinate, `t1`, `t2`) counts, at the one place in each strip where `t1'` and `t2'` pass `2/3`. There the sum of `w` along the half circle is the number of changes of the sign `sec(z) = +-z~`. It is odd, because the sign is `+` at the beginning, where `z~` is near `y0`, and `-` at the end, where `z~` is near `-y0`.

*A small test on five explicit maps, `sphere_test.py`, was written but never run. So (4.3) has no numerical check.*

## 5. `r` is not a homotopy equivalence

If it were, then `s r` would be homotopic to the identity, because `r s` is. Restrict this to the sphere `S^3 -> M -> X`. By (3.2), (4.2) and (4.3) `1 = g . vu` in `F_2[G]` for some `g` in `G`. So `vu` is an element of `G`. It is idempotent, since `(vu)^2 = vu`. So `vu = 1`. Contradiction. []

Then Part I of `lean_road.md` gives the manifold.

## 6. What this does not give

- `f` is not a homotopy equivalence, so `KirbyProblem526` is false, given the input. But this `f` is not shown to have a kernel on `pi_1`, so `HasCounterexample` as it is written does not follow.
- Part I wants a finite simplicial complex that is homotopy equivalent to `X`. That is one fixed space; `r` and `s` need no simplicial model.

## 7. If you stay with half (A)

The hard step there is that the map of complexes is onto on `pi_2`. It needs `H_1(N) = H_2(N) = 0` for the kernel `N`. For our group `N = St_5(R)`. There is an explicit proof for it that needs no Kunneth formula and no finite generation of `H_2`: every central extension of `St_n(R)` splits if `n >= 5` (Milnor, *Introduction to Algebraic K-Theory*, Theorem 5.10; quoted from memory). `H_1 = 0` is the commutator relation.
