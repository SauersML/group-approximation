---
rg: 2
id: displacement-adds-over-commuting-copies-proof
kind: route
title: "The shortest displacement of each copy is fixed by the other copy and at right angles to everything the other copy does; a nearest-point projection makes both short at once"
target: displacement-adds-over-commuting-copies
requires: []
---

We may regard `H` as a real Hilbert space, with the real part of the scalar product; then the linear part of each isometry is linear. By induction it is enough to treat `N = 2`: `i_1` commutes with the homomorphism `i_2 ... i_N`. Write `i = i_1 i_2`, let `r` be the linear part of the action, `b_v(g) = gv - v` for `g` in `B`, so `b_v(gk) = b_v(g) + r(g) b_v(k)`. For `j = 1, 2` let `y_j(v)` be the list of all `b_v(i_j(f))`, `f` in `T`, and `y(v)` the list of all `b_v(i(f))`. These are elements of the Hilbert space `H^T`, and they depend on `v` in an affine and continuous way. An element `r(g)` acts on `H^T` in each component.

**1. The shortest elements.** The set of all `y_j(v)` is an affine subspace. Let `p_j` be the shortest element of its closure. Then

    |p_j|^2 = E(i_j) = <y_j(v), p_j>      for all v.

For `g` in `i_2(C)` we have `r(g) y_1(v) = y_1(gv)`, as `g` commutes with `i_1(C)`. So `r(g)` maps the first affine subspace to itself, and it fixes `p_1`, because the shortest element is unique. In the same way `r(g) p_2 = p_2` for `g` in `i_1(C)`.

**2. Right angles.** Let `p_1(f)` be the component of `p_1` at `f`. The map `g -> <b_v(i_2(g)), p_1(f)>` on `C` is a homomorphism to the additive group of real numbers, since `r(i_2(g))` fixes `p_1(f)`. As `Hom(C, R) = 0`, it is 0. So `<y_2(v), p_1> = 0` for all `v`. In the same way `<y_1(v), p_2> = 0`. In the limit `<p_2, p_1> = 0`.

**3. At least the sum.** For `f` in `T`

    b_v(i(f)) = b_v(i_2(f)) + r(i_2(f)) b_v(i_1(f)) = b_v(i_1(f)) + r(i_1(f)) b_v(i_2(f)).

Take the product with `p_1(f)` in the first form. As `r(i_2(f))` fixes `p_1(f)`, step 2 gives `<y(v), p_1> = <y_1(v), p_1> = E(i_1)`. The second form gives `<y(v), p_2> = E(i_2)`. So `<y(v), p_1 + p_2> = E(i_1) + E(i_2) = |p_1 + p_2|^2`, hence `|y(v)|^2 >= E(i_1) + E(i_2)` for all `v`.

**4. At most the sum.** Let `e > 0`, and let `K` be the set of all `v` with `|y_1(v)|^2 <= E(i_1) + e`. It is closed, convex and not empty, and `i_2(C)` maps it to itself by step 1. So the nearest-point projection to `K` commutes with `i_2(C)`. It doesn't increase distances, so it doesn't make `|y_2(v)|` larger. Hence there is `v` in `K` with `|y_2(v)|^2 <= E(i_2) + e`. By step 1

    |y_j(v) - p_j|^2 = |y_j(v)|^2 - |p_j|^2 <= e      for j = 1, 2.

`y(v)` has the components `b_v(i_1(f)) + r(i_1(f)) b_v(i_2(f))`, and `r(i_1(f))` fixes `p_2(f)`. So `y(v)` has at most the distance `2 sqrt(e)` from `p_1 + p_2`. Let `e` tend to 0: `E(i) <= |p_1 + p_2|^2 = E(i_1) + E(i_2)`, where the last equality is step 2 again. QED

**The corollary.** If `i(f) = k i_2(f) k^-1` for `f` in `T`, then `E(i) = E(i_2)`, a finite number, and `E(i) >= E(i_1) + E(i_2)` gives `E(i_1) = 0`. Step 4 isn't needed for this.

**Case 3.** For a point `v` let `D(v)` be the sum of `|sv - v|^2` over `S`. If `i(f)` is a word of at most `r` letters in `S` and their inverses, then `|i(f)v - v| <= r D(v)^(1/2)`. So the sum over `f` in `S` is at most `|S| r^2 D(v)`, and `N E = E(i) <= |S| r^2 E`.

**The convex hull.** All infima may be taken over the convex hull of the orbit of `0` under `B`: the nearest-point projection to its closure commutes with `B` and doesn't increase distances, and `|gv - v|` is continuous in `v`.
