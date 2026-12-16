---
rg: 2
id: convex-polyhedra-need-many-edge-lengths-proof
kind: route
title: In a region of small curvature the two shortest sides of nested triangles get shorter at every step
target: convex-polyhedra-need-many-edge-lengths
requires: []
artifacts: [research/artifacts/op-rings/kleetope-two-steps.svg, research/artifacts/op-rings/kleetope_angle_check.py]
---
## 1. Notation

Let `G` be a polyhedral graph all of whose faces are triangles, `m >= 1`, and let `P` be a convex polyhedron in `R^3` with graph `K^m G`. By Whitney's theorem a 3-connected planar graph has only one embedding in the sphere up to homeomorphism, so we may think of `K^m G` as drawn on the boundary `∂P`, with straight edges, in the way in which it was built.

For `0 <= j <= m` a *triangle of stage `j`* is a face `Δ` of `K^j G`. Its three sides are edges of `P`. If `j < m`, the vertex that is put into `Δ` in step `j + 1` is called the *apex* of `Δ`; it is joined by edges of `P` to the three corners of `Δ`. The three sides of `Δ` form a closed curve on `∂P`. Let `D(Δ)` be the closed disc on `∂P` that is bounded by this curve and contains no vertex of `K^j G` other than the three corners of `Δ`, and `D°(Δ)` its interior. For two different triangles of the same stage the sets `D°` are disjoint. If `Δ'` is one of the three triangles into which the apex divides `Δ`, then `D(Δ') ⊂ D(Δ)`.

The *curvature* `κ(v)` of a vertex `v` of `P` is `2π` minus the sum of the angles at `v` of the faces of `P`. It is positive, and the sum over all vertices is `4π` (Descartes). Let `κ(Δ)` be the sum of `κ(v)` over the vertices `v` of `P` in `D°(Δ)`.

We use the standard description of curvature by normals. For a vertex `v` of a convex polyhedron `Q` let `N_Q(v)` be the set of unit vectors `u` for which the function `p ↦ <u,p>` attains its maximum over `Q` at `v`. Its area on the unit sphere is `2π` minus the sum of the face angles of `Q` at `v`.

## 2. The three angles at the apex

**Lemma 1.** Let `Δ = xbc` be a triangle of stage `j < m` with apex `y`. Then `x, b, c, y` do not lie in one plane, and

`∠byx + ∠xyc + ∠cyb >= 2π - κ(Δ)`.

*Proof.* The points `x, b, c` are vertices of `P`, so they are not on a line. Let `H` be the plane through them. First, `P ∩ H` is the triangle `xbc`. It contains the triangle. The edge `bc` of `P` is the intersection of `P` with some supporting plane `H'`, and `H' ≠ H` because `x` is not in `H'`. So `P ∩ H` lies on one side of the line `bc = H ∩ H'` in `H`. The same holds for the other two sides.

The point `y` is a vertex of `P`, hence an extreme point of `P`, and it is different from `x, b, c`. So it is not in the triangle `xbc`, and therefore not in `H`. This is the first claim.

The triangle `xbc` is not a face of `P`, because the closed curve `xbc` has vertices of `P` on both sides: `y` on one side, and on the other side a vertex of `K^j G`, which has at least four vertices. Hence `H` meets the interior of `P`, the set `∂P ∩ H` is exactly the closed curve `xbc`, and `∂P` without this curve consists of the two parts of `∂P` on the two open sides of `H`. By the Jordan curve theorem each of the two is connected, so `D°(Δ)` is one of them, namely the one that contains `y`.

Let `T` be the tetrahedron with corners `x, b, c, y`, and let `U` be the set of unit vectors `u` with `<u,y>` larger than each of `<u,x>`, `<u,b>`, `<u,c>`. Then `U` is `N_T(y)` without its boundary, so its area is `2π - (∠byx + ∠xyc + ∠cyb)`. We show that `U` is contained in the union of the sets `N_P(v)` over the vertices `v` in `D°(Δ)`. The area of this union is at most `κ(Δ)`, and the lemma follows.

Let `u ∈ U`, and let `v` be a vertex of `P` at which `<u,·>` is maximal on `P`. Then `<u,v> >= <u,y>`, so `v` is none of `x, b, c`. Suppose that `v` is not in `D°(Δ)`. Then `v` and `y` are on different open sides of `H`, and the segment from `y` to `v` meets `H` in a point `p` of `P ∩ H`, which is the triangle `xbc`. On the segment `<u,·>` is at least `<u,y>`. But on the triangle it is at most the largest of `<u,x>`, `<u,b>`, `<u,c>`, which is smaller than `<u,y>`. This is a contradiction. ∎

## 3. One step

**Lemma 2.** Let `Δ = xbc` be a triangle of stage `j < m` with apex `y` and with `κ(Δ) <= π/6`, and let `bc` be a side of `Δ`. If `|yb| >= |bc|` and `|yc| >= |bc|`, then `|yb| < |xb|` and `|yc| < |xc|`.

*Proof.* In the triangle `ybc` the side `bc` is a shortest side, so the angle opposite to it is at most `π/3`, that is, `∠cyb <= π/3`. By Lemma 1

`∠byx + ∠xyc >= 2π - π/6 - π/3 = 3π/2`.

Each of the two angles is smaller than `π`, so each is larger than `π/2`. In the triangle `byx` the angle at `y` is obtuse, so the opposite side `xb` is longer than `yb`. In the same way `xc` is longer than `yc`. ∎

## 4. Proof of the theorem

**Part 1.** For `m = 0` there is nothing to prove. Let `m >= 1`, and let `G` have at least `24` faces. The vertices of `G` have positive curvature and lie in no `D°(F)`, where `F` runs through the faces of `G`. So the sum of `κ(F)` over the at least `24` faces is smaller than `4π`, and some face `F_0` has `κ(F_0) < π/6`.

Let `ℓ_1 > ℓ_2 > ... > ℓ_k` be the different edge lengths of `P`. The *rank* of an edge of length `ℓ_i` is `i`, so shorter edges have larger rank. For a triangle `Δ` of some stage let `s(Δ)` be the sum of the two largest ranks among its three sides, that is, of the ranks of its two shortest sides. Then `2 <= s(Δ) <= 2k`.

We construct triangles `F_0, F_1, ..., F_m`, where `F_i` has stage `i`, such that `s(F_{i+1}) >= s(F_i) + 1`. Let `F_i = xbc` be given, with `i < m` and `bc` a shortest side, let `y` be its apex, and put `F_{i+1} = ybc`. By induction `κ(F_i) <= κ(F_0) < π/6`. Let `r` be the rank of `bc` and `q` the larger one of the ranks of `xb` and `xc`. So `q <= r` and `s(F_i) = r + q`.

- *Case A: `|yb| >= |bc|` and `|yc| >= |bc|`.* By Lemma 2 the rank of `yb` is larger than the rank of `xb`, and the rank of `yc` is larger than the rank of `xc`. So the larger one of the ranks of `yb` and `yc` is at least `q + 1`. As `bc` is a side of `F_{i+1}` as well, `s(F_{i+1}) >= r + q + 1`.
- *Case B: at least one of `yb`, `yc` is shorter than `bc`.* Such a side has rank at least `r + 1`, and `bc` has rank `r`. So `s(F_{i+1}) >= (r + 1) + r >= r + q + 1`.

![The two cases for the new corner y of the triangle xbc](artifacts/op-rings/kleetope-two-steps.svg)

Hence `2k >= s(F_m) >= s(F_0) + m >= m + 2`, that is, `k >= m/2 + 1`.

**Part 2.** Let `G` be any polyhedral graph. If `G` has `e` edges, then `KG` has `2e` faces, all of them triangles (one for each pair of a face and one of its sides), and `e >= 6`. So `K^2 G` has `6e >= 36` faces, all of them triangles. For `m >= 2` we have `K^m G = K^{m-2}(K^2 G)`, and part 1 gives at least `(m-2)/2 + 1 = m/2` different edge lengths. ∎

## 5. The consequences

*Growth.* `K^m T` has `4·3^m` triangular faces, so by Euler's formula it has `4·3^m/2 + 2 = 2·3^m + 2` vertices.

*Shapes of faces.* All faces of `P` are triangles, and every edge is a side of a face. If the faces belong to `t` classes of congruent triangles, there are at most `3t` edge lengths. So `3t >= m/2`.

*Higher dimension.* A pyramid over a polytope `Q` has a facet that is combinatorially equivalent to `Q`. By induction every polytope of the combinatorial type of a `(d-3)`-fold pyramid over a polyhedron with graph `K^m G` has a three-dimensional face with graph `K^m G`. This face is a convex polyhedron, its edges are edges of the polytope, and part 2 applies to it. ∎

**Remark.** Convexity is used in two places: in the proof of Lemma 1, and in the fact that the curvature is positive at every vertex; its total is `4π`. The number `24` is `4π` divided by `π/6`, and `π/6` is the largest curvature for which the last step of Lemma 2 gives two obtuse angles.

**A numerical check, not part of the proof.** The script `research/artifacts/op-rings/kleetope_angle_check.py` builds one random convex realization of `K^5` of an octahedron (974 vertices) and looks at its 968 subdivided triangles. Lemma 1 holds in all of them up to rounding. Of these triangles 964 have curvature at most `π/6`; Case A occurs 308 times and Case B 659 times (a triangle with several shortest sides is counted once for each), Lemma 2 holds in every Case A, and the sum of ranks grows at every step.
