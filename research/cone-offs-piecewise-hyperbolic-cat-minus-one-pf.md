---
rg: 2
id: cone-offs-piecewise-hyperbolic-cat-minus-one-pf
kind: route
title: Convex hull in anti-de Sitter space of a net and one point for each boundary plane
target: cone-offs-piecewise-hyperbolic-cat-minus-one
requires: []
---

**The theorem of Charney and Davis.** Let `C` be a convex polyhedral set with nonempty interior in hyperbolic space `H^n`, that is, an intersection of finitely many closed half-spaces; it need not be compact. The *polar dual* `C*` is the piecewise spherical complex that has for every proper face of `C` the spherical polytope of the unit outer normal directions at that face, with the inclusions given by those of the faces. A vertex of `C` gives a cell of dimension `n - 1`, a facet gives a point.
(CD) *`C*` is CAT(1), so every closed local geodesic in `C*` has length at least `2 pi`. If `C` is compact, the length is greater than `2 pi`.* R. Charney and M. Davis, *The polar dual of a convex polyhedral set in hyperbolic space*, Michigan Math. J. 42 (1995), 479--510, Theorem 4.1.1 and Corollary 4.3.1 (numbers of the preprint); for non-compact `C` see also the correction, Michigan Math. J. 43 (1996), 619. Length `2 pi` occurs only at cusps of `C`. We use the compact case only. "Closed geodesic" always means closed local geodesic. For `n = 2` the compact case of (CD) says that the exterior angles of a compact polygon add up to more than `2 pi`; for `n = 3` see also I. Rivin and C. Hodgson, Invent. Math. 111 (1993).

## Step 0. The setting

`R^(n,1)` has the form `<,>` with one minus sign, and `H^n = {<x,x> = -1}`, one sheet. `G = pi_1(M)` acts on `H^n` and linearly on `R^(n,1)`. The universal cover of `M` is `H^n` minus disjoint open half-spaces. Each of them is bounded by a plane `Pi = n_Pi^perp` with `<n_Pi, n_Pi> = 1`, where `n_Pi` points out of the cover. Let `t_Pi(x)` be the signed distance of `x` to `Pi`, positive on the side of the cover, so `<x, n_Pi> = -sinh t_Pi(x)`. As `b < BW`, the sets `{t_Pi <= b'}` for different `Pi` are disjoint for some `b' > b`.

The map `y -> (y, 1)/sqrt(1 - <y,y>)` sends `{y : <y,y> < 1}` into the quadric `<y,y> - v^2 = -1` in `R^(n,2)`, anti-de Sitter space. It sends affine subspaces to intersections with linear subspaces. If such a linear subspace has signature `(k, 1)`, its intersection with the quadric is hyperbolic space of dimension `k`. So an affine polytope in `{<y,y> < 1}` whose affine hull is of this kind becomes a hyperbolic polytope. `G` acts by isometries.

## Step 1. The vertices and the cells

Let `0 < a` be small, with `s = a/sinh(b) < 1`, and let `V` be a `G`-invariant set in the region `{t_Pi >= b for all Pi}`, finite modulo `G`, such that every point of this region has distance at most `eta` from `V`. Let `W` consist of all `a v`, `v` in `V`, and all `s n_Pi`. For `x` in `H^n` let `h(x)` be the minimum of `-<x, w>` over `w` in `W`. Here

    -<x, a v> = a cosh d(x, v),        -<x, s n_Pi> = a sinh t_Pi(x) / sinh(b).

Let `C_w` be the set of `x` where the minimum is attained at `w`. These cells are convex, they are given by linear inequalities, they cover `H^n`, they are locally finite, and `G` permutes them.

*The cells of the planes.* If `t_Pi(x) <= b`, then `x` lies in `C_w` for `w = s n_Pi`, because this vertex gives at most `a`, and all others give at least `a`. We write `C_Pi` for this cell. *The other cells.* If `x` lies in `C_w` for `w = a v`, then `a <= a cosh d(x, v) <= a sinh t_Pi(x)/sinh(b)`, so `t_Pi(x) >= b` for all `Pi`; then some point of `V` has distance at most `eta` from `x`, so `d(x, v) <= eta`. So these cells are compact. They have interior points near `v`: if `t_Pi(v) = b` for some `Pi`, go from `v` away from `Pi`; then `sinh t_Pi` grows to first order and `cosh d(x, v)` only to second order.
Last, if `x` lies in `C_Pi` and `t_Pi(x) >= b`, then `sinh t_Pi(x) <= sinh(b) cosh(eta)`, or another plane `Pi'` has `t_(Pi')(x) < b`, which is impossible as then `x` is in the interior of `C_(Pi')`. So `C_Pi` lies in `{t_Pi <= b_1}`, where `b_1 -> b` as `eta -> 0`. For small `eta` different `C_Pi` are disjoint.

## Step 2. The polytopes

Let `x` be a vertex of this decomposition of `H^n` and `F_x` the convex hull of the `w` with `x` in `C_w`. All of them lie in the affine hyperplane `-<x, y> = h(x)`. Its linear span in `R^(n,2)` is the orthogonal complement of the vector `N_x = (x, -h(x))`, whose norm is `-1 - h(x)^2 < 0`. So this span has signature `(n, 1)`. On the hyperplane the function `<y,y>` is convex, since `x` is timelike, so it is at most `max(-a^2, s^2) < 1` on `F_x`. So `F_x` is a compact hyperbolic polytope. It has dimension `n`, as `x` is a vertex. Its faces correspond to the faces of the decomposition that contain `x`.

Let `Y` be the complex glued from all `F_x`, with one cell for each face of the decomposition, dual to it. The vertices `x` lie in the region `t_Pi >= b`, so they are finite in number modulo `G`, and `G` acts freely on them. So `Y/G` is glued from finitely many hyperbolic polytopes.

*`Y/G` is homeomorphic to `M^`.* The barycentric subdivision of `Y` is the complex of chains of faces of the decomposition. The faces of the compact cells give the barycentric subdivision of `H^n` minus the interiors of all `C_Pi`. The remaining chains contain some `C_Pi`; they form the cone over the barycentric subdivision of the boundary of `C_Pi`, all of whose faces are compact. Every ray from `Pi` orthogonal to `Pi` into the cover leaves `C_Pi` exactly once, since `C_Pi` is convex and contains `{t_Pi <= b}` and lies in `{t_Pi <= b_1}`.
So `H^n` minus the interiors of the `C_Pi` is `G`-equivariantly homeomorphic to the universal cover of `M`, by moving points along these rays inside the disjoint collars `{0 <= t_Pi <= b'}`. The stabilizer of `Pi` in `G` is the group of a boundary component `S`, and it fixes the vertex `s n_Pi`. So `Y/G` is `M` with a cone on each boundary component.

## Step 3. The links

Let `w` be in `W` and `p` its point in anti-de Sitter space. `T = p^perp` has signature `(n, 1)`. For `x` in `C_w` the vector `N_x = (x, <x, w>)` is orthogonal to `p`, so it lies in `T`. It depends linearly on `x`, and `x -> (x, <x, w>)` is a linear isomorphism from `R^(n,1)` to `T`. For the vertices `x` of `C_w` the vector `N_x` is a normal vector of `F_x`. It is timelike, so it gives a point of the hyperbolic space `H(T)`. So the cone of `F_x` at `p` is the set of directions in `T` that is dual to the cone of the image of `C_w` at the point `N_x`.

*`w = a v`.* The cell `C_w` is a compact polytope, and so is its image in `H(T)`. The link of `Y` at `p` is the polar dual of this image. It is CAT(1) by (CD). The stabilizer of `v` in `G` is trivial, so it is also the link in `Y/G`.

*`w = s n_Pi`.* Let `S` be the boundary component that belongs to `Pi`, and `H` the stabilizer of `Pi` in `G`, so `S = Pi/H`. The link of `Y` at `p` is a complex `L~` dual to the boundary of `C_Pi`: a cell of dimension `n - 1` for every vertex of `C_Pi`, and all other cells are faces of these, because the proper faces of `C_Pi` are compact. The image of `C_Pi` in `H(T)` need not be an intersection of half-spaces, since `C_Pi` has points at infinity whose images are inside `H(T)`; so we argue with finitely many facets. The link in `Y/G` is `L = L~/H`. `H` acts freely on `L~`, and `L~` is homeomorphic to the boundary of `C_Pi`, so to `R^(n-1)`; so it is simply connected.

(a) *`L~` has no closed geodesic of length at most `2 pi`, and it is locally CAT(1).* A closed geodesic `c` in `L~` meets only finitely many cells. Let `x_1, ..., x_m` be the vertices of `C_Pi` whose cells contain a point of `c`, and `E` the intersection of the half-spaces of `H(T)` that belong to the finitely many facets of `C_Pi` through one of the `x_i`, and of a compact convex polytope `K` that has the images of all `x_i` in its interior. So `E` is a compact polytope with nonempty interior, and the facets that come from `K` do not meet the faces `Phi` below. Let `q` be a point of `c`, in the interior of the cell dual to a proper face `Phi` of `C_Pi`. `Phi` is a compact polytope, and the cells of its vertices contain `q`, so all vertices of `Phi` are among the `x_i`. Every facet of `Phi` contains such a vertex, so it lies in a facet of `C_Pi` on our list. Hence the facets on the list already cut out `Phi`, and `Phi` (that is, its image) is a face of `E`.
The facets of `C_Pi` that contain a given face of `Phi` are on the list too. So the faces of `E` inside `Phi` are the faces of `Phi`, with the same normal directions, and the cells around `q` in `E*` are the same as in `L~`. So `c` is a closed geodesic of `E*`, and by (CD) it is longer than `2 pi`. In the same way every point of `L~` has a neighborhood that is isometric to an open set of some `E*`, so `L~` is locally CAT(1).

(b) *Closed curves in `L` that are not null-homotopic.* The unit vectors in `T` form a de Sitter space, and `L~` is a piecewise spherical, spacelike hypersurface in it: the union of the sets of directions at `p` towards the points of `F_x`. Let `L_0` be the set of directions at `p` towards the points of `Q = {a x : t_Pi(x) = b}`. For `x` with `t_Pi(x) = b` the hyperplane `-<x, y> = a` contains `s n_Pi` and touches `Q` at `a x`. So the tangent space of `L_0` at the direction towards `a x` is orthogonal to `N_x`.
The cells of `L~` lie in the hyperplanes orthogonal to `N_x`, where `x` is a vertex of `C_Pi`, so `b <= t_Pi(x) <= b_1`, and the vertices of this cell are the directions towards `a v` with `d(x, v) <= eta`. `H` acts on everything by isometries and cocompactly. So as `eta -> 0`, with `a` fixed, `L~` converges to `L_0` uniformly, together with the tangent spaces. In coordinates: with `m = (n_Pi, s)/sqrt(1 - s^2)` the space `T` is the orthogonal sum of the span of `Pi` and the line of `m`, the unit vectors `sinh(r) y - cosh(r) m` with `y` in `Pi` and `r > 0` form an open part of the de Sitter space with the metric `-dr^2 + sinh(r)^2 g_Pi`, and `L_0` is the set `sinh(r) = lambda` in it, with the constant `lambda` below. Project `(r, y)` to `y`, that is, a neighborhood of `L_0` to `L_0` along the timelike geodesics orthogonal to `L_0`. For small `eta` this gives an `H`-equivariant map from `L~` to `L_0` that lengthens curves at most by a factor that tends to `1`.

*The metric on `L_0`.* The points of `T` and the directions are computed with `p = (s n_Pi, 1)/sqrt(1 - s^2)` and `q = (a x, 1)/sqrt(1 + a^2)`, `t_Pi(x) = b`. As `s a sinh(b) = a^2`, the product of `p` and `q` in `R^(n,2)` is the constant `-c`, `c = sqrt((1 + a^2)/(1 - s^2))`, and the unit direction is `(q - c p)/sqrt(c^2 - 1)`. Here `c^2 - 1 = (a^2 + s^2)/(1 - s^2) = a^2 coth(b)^2/(1 - s^2)`. When `x` moves with speed `cosh(b)`, its foot point in `Pi` moves with speed 1, and `q` moves with speed `a cosh(b)/sqrt(1 + a^2)`. So `L_0` is isometric to `Pi` with the metric multiplied by

    lambda = sinh(b) sqrt((1 - s^2)/(1 + a^2)).

So a closed curve in `L_0/H` that belongs to a nontrivial element of `H` has length at least `2 lambda inj(S)`. A closed curve in `L` that is not null-homotopic belongs to a nontrivial element of `H`, and so does its image in `L_0/H`. `lambda` tends to `sinh(b)` as `a -> 0`, and `sinh(b) inj(S) > pi`. Choose first `a` so small that `2 lambda inj(S) > 2 pi`, for all boundary components, and then `eta` so small that all closed curves in `L` that are not null-homotopic are longer than `2 pi`.

By (a) and (b) the finite complex `L` is locally CAT(1) and has no closed geodesic of length less than `2 pi`: a closed geodesic that is null-homotopic lifts to a closed geodesic in `L~`. So `L` is CAT(1) (Bridson and Haefliger, II.5.4). For `n = 2` the link is a circle, and we have shown that it is longer than `2 pi`.

The link of `Y/G` at a point inside a cell of positive dimension is a spherical suspension or join of a sphere with a link in one of the vertex links above, so it is CAT(1). So `Y/G` is locally CAT(-1). This proves the theorem.

## The corollary

In the proof of Theorem 1.3 of Manning and Ruffoni the 3-pseudomanifolds are cone-offs of compact hyperbolic 3-manifolds `M` with totally geodesic boundary, and there are numbers `b < BW` and `c > pi/sinh(b)` with `inj(dM) > c`. So the theorem applies. By the same Theorem 1.3 the fundamental group contains an infinite quasiconvex subgroup with property (T); quasiconvexity in a hyperbolic group does not depend on the metric. By their Corollary 1.4 the group is not cubulable. QED

**Why a warped product cannot keep the metric of `M` on the main part.** Suppose that near a cone point the metric is `dr^2 + f(r)^2 g`, with `g` the metric of `S`, that it is locally CAT(-1), and that it continues the hyperbolic metric at distance `b` from the boundary. Then `f'' >= f`, and `f' >= 0`, as `f` is convex, `f >= 0` and `f = 0` at the cone point; so `(f')^2 - f^2` does not decrease. It is at least `0` at the cone point, but `sinh(b)^2 - cosh(b)^2 = -1` at the other end. In the construction the main part is close to `M` scaled by `a/sqrt(1 + a^2)`.
