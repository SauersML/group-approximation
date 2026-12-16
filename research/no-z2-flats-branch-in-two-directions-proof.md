---
rg: 2
id: no-z2-flats-branch-in-two-directions-proof
kind: route
title: Slide a large disc until it hits the boundary; then many deck transformations preserve one parallel set, and they cannot all commute
target: no-z2-flats-branch-in-two-directions
requires:
  - no-z2-with-flats-forces-branching-lines
---

`Gamma` acts on `X~` by deck transformations, freely, properly and cocompactly.

## 0. Preliminaries

The set `Omega(f)` is closed under limits, under translations of the plane and under `Gamma`.

*Tilings.* The image of a flat is a subcomplex, so `f` cuts `R^2` into cells of `X`. Its edges are straight segments whose directions lie in a finite set: two edges at a common vertex enclose a sum of angles of cells, all angles are multiples of `pi/q` for some `q`, and the edges form a connected graph. The same finite set of directions `Theta` serves for all flats in `Omega(f)`.
So for every `r` the maps `x -> f'(y + x)`, `|x| <= r`, with `f'` in `Omega(f)` and `y` a vertex of the tiling of `f'`, fall into finitely many classes under `Gamma`: there are finitely many images up to `Gamma`, and for a given image the map is fixed by where it sends one edge at 0 and by the orientation. Call the class of this map the *`r`-type* of `y`.

*Agreement sets.* For `f_1, f_2` in `Omega(f)` let `C(f_1,f_2) = {x : f_1(x) = f_2(x)}`. It is closed, and convex, since geodesics in `X~` are unique. If it has interior points, it is the preimage of `f_1(R^2) cap f_2(R^2)`: on the preimage, which is convex, `f_2^{-1} f_1` is an isometric embedding into the plane that is the identity on an open set.
So its boundary consists of edges, and it is the intersection of at most `2|Theta|` half-planes whose boundary lines have directions in `Theta`.

## 1. A flat with at most one branching direction

Let `u` be a direction such that `f` has no branching direction other than `u`.

**Claim.** There is an `R` such that for all `f_1, f_2` in `Omega(f)` that agree on some disc of radius `R`, the set `C(f_1,f_2)` contains a line of direction `u`.

*Proof.* Otherwise there are for every `n` flats `f_1^n, f_2^n` in `Omega(f)` such that `C_n = C(f_1^n,f_2^n)` contains a disc `D` of radius `n` but no line of direction `u`. The set `C_n` does not contain all translates of `D` along `u`; for otherwise it would contain the line through the centre.
Slide `D` in direction `u` or `-u` until it is about to leave `C_n`. Then it touches the boundary of `C_n` at a point `p_n` where the outward normal is not perpendicular to `u`. So `p_n` lies inside a side of `C_n` whose direction `w_n` in `Theta` is not `u`. (At a corner of `C_n` no disc in `C_n` can touch.)

Let `y_n` be an end of an edge of this side that contains `p_n`; it is a vertex of both tilings, at bounded distance from `p_n`. Pass to a subsequence such that `w_n = w` and the normal are constant and, for each `r`, the `r`-type of `y_n` for `f_1^n` and for `f_2^n` is eventually constant, with common elements `g_n` of `Gamma`:
since `f_1^n(y_n) = f_2^n(y_n)`, we can move this vertex to one of finitely many vertices by one `g_n`, and then only finitely many maps are possible on each ball. So `g_n f_i^n(y_n + x)` converges to a flat `f_i^*` in `Omega(f)`, and on every ball it is eventually equal to it. Hence on every ball `C(f_1^*,f_2^*)` is eventually equal to `C_n - y_n`.
The sets `C_n - y_n` lie on one side of the line through 0 with direction `w`, and they contain discs of radius `n` that touch this line at bounded distance from 0. So `C(f_1^*,f_2^*)` is a closed half-plane with boundary direction `w != u`. This contradicts the choice of `u`.

## 2. Many deck transformations preserve one parallel set

Take `R` from the claim. The disc of radius `r` about 0 contains at least `c r^2` vertices of the tiling of `f`, for large `r` and some `c > 0`. There are finitely many `R`-types. So there is a type such that the set `I` of the vertices of this type has at least `c' r^2` elements in this disc for infinitely many integers `r`, with `c' > 0`. Fix `y_1` in `I`.
For `y` in `I` there is a unique `g_y` in `Gamma` with

```text
g_y f(y_1 + x) = f(y + x)    for |x| <= R.
```

The flat `f_y(x) = g_y f(x + y_1 - y)` is in `Omega(f)` and agrees with `f` on the disc of radius `R` about `y`. By the claim there is a line `l_y` of direction `u` with `g_y f(l_y + y_1 - y) = f(l_y)`, point by point.

Let `L = f(R u)`. The union of all lines parallel to `L` splits as `L x T` with `T` convex. The element `g_y` maps a line parallel to `L` to a line parallel to `L`, with the same direction. So `g_y` lies in the group `G` of all `g` in `Gamma` such that `gL` is parallel to `L` with the same direction. `G` preserves `L x T` and its splitting, and acts on the factor `L` by translations: this is a homomorphism `s: G -> R`.

**Suppose two of the `g_y` do not commute.** Their commutator `g` is not 1, and `s(g) = 0`. So `g` moves every point of `L` to the nearest point of the parallel line `gL`. By part 2 of `no-z2-with-flats-forces-branching-lines`, `Gamma` contains `Z^2`.

**Suppose they all commute.** They generate an abelian group `A`, which is torsion-free, as `Gamma` is. Suppose that `A` does not contain `Z^2`; then any two elements of `A` have a common power, up to exponents that are not 0. Let `|a|` be the translation length of `a` on `X~`. Every `a != 1` in `Gamma` is a hyperbolic isometry, `|a^k| = |k| |a|`, and the translation lengths of elements of `Gamma`
form a discrete set: conjugation does not change them, an axis can be moved to meet a fixed compact set, and only finitely many elements move a point of this set by at most a given amount. So `A` is isomorphic to a subgroup of the rational numbers on which `|a|` is a multiple of the absolute value, and by discreteness it is cyclic, generated by some `c` with `|c| > 0`. (`A` is not trivial, since `g_y != g_z` for `y != z`.) Now `g_y = c^{m(y)}` with different integers `m(y)`, and

```text
|y - y_1| = d(f(y_1), g_y f(y_1)) >= |m(y)| |c|.
```

So at most `2r/|c| + 1` elements `y` of `I` satisfy `|y - y_1| <= r`. This contradicts the quadratic growth of `I`.

So `Gamma` contains `Z^2` in all cases, and the theorem is proved.

## 3. Square complexes

In a flat of a square complex every vertex has four squares around it, so the edges have only two directions, and the sides of agreement sets with interior points are lines of the grid. So the two branching directions are the horizontal and the vertical one.
