---
rg: 2
id: neighbours-on-circles-are-zigzag-weights-proof
kind: route
title: Send a vertex to infinity, compare the two views of an edge, and count angles
target: neighbours-on-circles-are-zigzag-weights
requires: []
artifacts: [research/artifacts/op-rings/six-neighbours-on-a-circle.svg, research/artifacts/op-rings/six_neighbours_check.py]
---
## 1. The two views of an edge

Orient `S`. Let `z` be a circle drawing. Moebius maps that reverse the orientation change the sense in the definition, so after one of them, if necessary, the sense is this: if a Moebius map that preserves the orientation sends `z(v)` to `∞` and `C_v` to the unit circle, then the neighbours `w_1, ..., w_d` of `v`, in positive order around `v`, go to points `e^{iφ_1}, ..., e^{iφ_d}` with `φ_1 < φ_2 < ... < φ_d < φ_1 + 2π`. This map is unique up to a rotation. Let `T_i = v w_i w_{i+1}` (indices modulo `d`), and let the *angle* of the corner `(v; T_i)` be `α(v; T_i) = φ_{i+1} - φ_i` (with `φ_{d+1} = φ_1 + 2π`). These angles are positive and add up to `2π` at every vertex.

**Lemma 1.** Let `abc` and `abd` be the two triangles at the edge `ab`. Then `α(a; abc) = α(b; abd)` and `α(b; abc) = α(a; abd)`. So `α` is constant on every zigzag.

*Proof.* Let `a, b, c` be in positive order; then `b, a, d` are in positive order as well. Consider the cross-ratio

`X = (c - b)(d - a) / ((b - d)(c - a))`

of the four image points. Moebius maps that preserve the orientation do not change it. It also does not change if we exchange `a` with `b` and at the same time `c` with `d`.

Send `a` to `∞`. Then `X = (c - b)/(b - d)`, and `d, b, c` are consecutive neighbours of `a` in positive order. Let `A = α(a; abc)` and `D = α(a; abd)`. If the three points are `e^{iφ_d}, e^{iφ_b}, e^{iφ_c}` with `φ_b - φ_d = D`, `φ_c - φ_b = A`, then

`X = e^{i(A+D)/2} · sin(A/2) / sin(D/2)`.

As `a` has at least three neighbours, `A + D < 2π`. The same computation at `b`, with the exchange, gives

`X = e^{i(B'+B)/2} · sin(B'/2) / sin(B/2)`, where `B' = α(b; abd)`, `B = α(b; abc)`, `B + B' < 2π`.

The numbers in the exponents lie in `(0, π)`, so `A + D = B + B' =: 2θ` with `0 < θ < π`, and

`sin(A/2) / sin(θ - A/2) = sin(B'/2) / sin(θ - B'/2)`.

The function `t ↦ sin t / sin(θ - t)` has derivative `sin θ / sin²(θ - t) > 0` on `(0, θ)`. So `A = B'`, and then `D = B`. ∎

## 2. Proof of Theorem 1

By Lemma 1 a circle drawing gives positive angles on the zigzags with sum `2π` at every vertex, and Moebius maps that preserve the orientation do not change them. Two drawings with the sense chosen in Section 1 can be equivalent only by such a map, because the others change the sense.

*The angles determine the drawing.* By the formula for `X` they determine the cross-ratio at every edge. If the images of the corners of one triangle are given (three different points, because `z(a)` is not on `C_a`), the cross-ratio at an edge of it determines the image of the fourth point. As `S` is connected, everything is determined by the images of the corners of one triangle, and these can be moved to any three points.

*Every solution occurs.* Let positive angles be given that are constant on zigzags and have sum `2π` at every vertex. Every vertex has at least three corners, so two corners at one vertex have angles with sum less than `2π`. For an edge `ab` as above put `X_{ab} = e^{i(A+D)/2} sin(A/2)/sin(D/2)` with `A = α(a; abc)`, `D = α(a; abd)`. Since `A = α(b; abd)` and `D = α(b; abc)`, we get the same number if we start from `b`.

For a vertex `v` with corner angles `α_1, ..., α_d` the points `∞` for `v` and `e^{iφ_j}` with `φ_{j+1} - φ_j = α_j` for `w_j` form a *model star*. It is well defined because the sum is `2π`, and it has the cross-ratio `X_{v w_j}` at every edge `v w_j`.

Now start with three different points for the corners of one triangle, and go from triangle to neighbouring triangle; at each step the new corner is determined by the cross-ratio at the common edge. (The new point is different from the two old ones on the edge, since `X` is not `0` or `∞`.) If we go once around a vertex `v`, we come back to the same points, because all triangles at `v` are the images of the triangles of the model star under one Moebius map. As `S` is simply connected, every closed walk through triangles is a product of walks around single vertices and walks back and forth. So the points of a triangle do not depend on the way to it. The triangles around `v` give the same point for `v`, so we get a map `z` on the vertices. The star of every `v` is the image of the model star, so `z` is a circle drawing with the given angles. ∎

## 3. The corners near a vertex

Let `v` have the neighbours `w_1, ..., w_d` and corner angles `α_i = α(v; T_i)`. Let `S_i` be the triangle at the edge `w_i w_{i+1}` different from `T_i`, and `u_i` its third corner.

**Lemma 2.** At `w_i` the corners have the angles

`T_i: α_{i-1}`, `T_{i-1}: α_i`, `S_i: α_{i+1}`, `S_{i-1}: α_{i-2}`.

*Proof.* `T_{i-1}` and `T_i` share the edge `v w_i`, so `(v; T_{i-1})` is linked with `(w_i; T_i)`, and `(v; T_i)` with `(w_i; T_{i-1})`. This gives the first two. The corner `(w_{i+1}; T_i)` has angle `α_{i+1}` by the second one, and it is linked across `w_i w_{i+1}` with `(w_i; S_i)`. The corner `(w_{i-1}; T_{i-1})` has angle `α_{i-2}` by the first one, and it is linked across `w_{i-1} w_i` with `(w_i; S_{i-1})`. ∎

**Small degrees.** Let `T` have a circle drawing.

*`d = 3`.* The triangles `T_{i-1}, T_i, S_i` at `w_i` are different, and their angles at `w_i` are `α_i, α_{i-1}, α_{i+1}`, with sum `2π`. So `w_i` has no other corner and has degree `3`. Hence `S_i = S_{i-1} = w_1 w_2 w_3` for all `i`, and `T` is the boundary of a tetrahedron.

*`d = 4`.* By the first case no `w_i` has degree `3`, so `T_{i-1}, T_i, S_i, S_{i-1}` are different (`S_{i-1} = S_i` would give `w_i` degree `3`). Their angles at `w_i` are all four `α_j`, with sum `2π`. So `w_i` has degree `4`, and `S_{i-1}`, `S_i` share an edge at `w_i`, that is, `u_{i-1} = u_i`. So all `u_i` are the same vertex `u`, and `T` is the boundary of the octahedron with opposite vertices `v` and `u`.

## 4. Proof of Theorem 2

*Zigzags.* In the triangular lattice every zigzag lies in the strip between two neighbouring parallel lattice lines, and for each of the three directions of lines and each such strip there is one. Let the lines of direction `i` be numbered by integers, and let `s_i(k)` be the angle of the zigzag in the strip between the lines `k` and `k + 1`. We choose the numbering so that three lines, one from each direction, with numbers `k, l, m` meet in a vertex exactly if `k + l + m = 0`. At such a vertex there are six corners. In each of the six strips at the vertex the vertex is on the boundary line of the strip and has three corners in the strip; the middle one of them belongs to the zigzag of this strip. So the six corners belong to the six different strips, and the condition is

`W_1(k) + W_2(l) + W_3(m) = 2π` for all `k + l + m = 0`, where `W_i(k) = s_i(k-1) + s_i(k)`.

Comparing `(k+1, l, m-1)` with `(k, l, m)` gives `W_1(k+1) - W_1(k) = W_3(m) - W_3(m-1)` for all `k` and `m`. So both are a constant `λ`, and `W_1(k) = W_1(0) + λk`. As `W_1 > 0` on all integers, `λ = 0`. By symmetry all `W_i` are constant, so `s_i(k)` depends only on `i` and on the parity of `k`. Conversely any six positive numbers `s_i(0), s_i(1)` with sum `2π` give a solution. The six corners at a fixed vertex belong to the six different pairs (direction `i`, parity of `k`), so the six angles at this vertex can be prescribed, and they determine the drawing. This is the first part.

*The explicit family.* Write `P = 1 + m` with `m = e^{iδ}`, `|δ| <= π`. Then `|P| = 2 cos(δ/2)`, so `√3 < |P|` means `|δ| < π/3`. Let `Λ = Z[ω]` be the triangular lattice, in which the neighbours of `λ` are `λ + 1, λ - ω², λ + ω, λ - 1, λ + ω², λ - ω`, in this cyclic order. Since `1 + ω + ω² = 0`, every element of `Λ` has exactly one form `2μ + ε` with `μ ∈ Λ` and `ε ∈ {0, 1, ω, ω²}`. Define

`f(2μ + ε) = Pμ + ε`.

The image of `f` is the set in the theorem. We have `f(λ + 2μ) = f(λ) + Pμ` and `f(ωλ) = ω f(λ)`. So it is enough to look at the neighbours of `λ = 0` and of `λ = 1`: every point of `Λ` comes from one of these two by translations by `2Λ` and multiplication by `ω`.

*Neighbours of `0`.* From `-1 = 2(-1) + 1` we get `f(-1) = 1 - P = -m`, and in the same way `f(-ω) = -ωm`, `f(-ω²) = -ω²m`. So the neighbours `1, -ω², ω, -1, ω², -ω` of `0` go to points of absolute value `1` with the arguments

`0, π/3 + δ, 2π/3, π + δ, 4π/3, 5π/3 + δ`.

They increase, because `|δ| < π/3`. So the images lie in the right order on the circle of radius `1` around `f(0) = 0`.

*Neighbours of `1`.* They are `2`, `1 - ω² = 2 + ω`, `1 + ω = -2ω² + ω²`, `0`, `1 + ω² = -2ω + ω`, `1 - ω = 2 + ω²`, in this cyclic order, with the images `P, P + ω, ω² - Pω², 0, ω - Pω, P + ω²`. Their differences to the point `m = P - 1` are

`1, 1 + ω = -ω², ω² - (1+m)ω² - m = ωm, -m, ω - (1+m)ω - m = ω²m, 1 + ω² = -ω`.

They have absolute value `1` and the arguments `0, π/3, 2π/3 + δ, π + δ, 4π/3 + δ, 5π/3`, which increase. So the images lie in the right order on the circle of radius `1` around `m`. 

*The points are inside the hexagons.* In both hexagons the arcs between consecutive corners are at most `π/3 + |δ| < π`, so the centres `0` and `m` are inside. The point `f(1) = 1` is inside the second hexagon as well. By complex conjugation we may assume `δ >= 0`. Then `1 - m = 2 sin(δ/2) e^{i(δ/2 - π/2)}`, and this direction is the middle between the arguments `4π/3 + δ` and `5π/3` of two consecutive corners. The side between them has the distance `cos(π/6 - δ/2)` from `m`, and `cos(π/6 - δ/2) - 2 sin(δ/2) = √3 cos(π/3 + δ/2) > 0`, because `δ < π/3`. So `1` lies on the segment from `m` to the midpoint of this side, before the midpoint. Hence for every `λ` the point `f(λ)` lies inside both its circle and the convex hexagon whose corners are the images of the neighbours, in the right order. In particular `f` is a circle drawing (all points lie inside their circles, so the sense is the same for all). Extend `f` linearly to the triangles of the lattice. At every vertex the six image triangles fill a neighbourhood of `f(λ)` once, so the extension is a local homeomorphism of the plane. It satisfies `f(p + 2μ) = f(p) + Pμ`, so it induces a local homeomorphism from the compact torus `C/2Λ` to the torus `C/PΛ`. This is a covering, so `f` itself is a covering of the plane by the plane, hence a homeomorphism. So the image triangles form a triangulation of the plane. For `P = 2` the map `f` is the identity.

*Different parameters.* The corner angles at `0` are `π/3 + δ` and `π/3 - δ` in turns, since `f(0)` is the centre of its circle. For `Im P >= 0`, that is, `0 <= δ < π/3`, the largest corner angle at `0` determines `δ`, and at all other vertices the same two numbers occur, because at every vertex the six corners belong to the six different pairs (direction, parity), and the angle depends only on the pair. So by Theorem 1 different `δ` give inequivalent drawings, however the vertices are matched. ∎

## 5. Proof of Theorem 3

Let `Q` be as in the theorem, and let `z` be the inclusion of its corners into the sphere. Send a corner `v` to `∞`, so that the sphere becomes the plane with the point `∞`. Planes through `v` become lines, and the convexity of `Q` at `v` says that the lines through the pairs `w_i, w_{i+1}` bound a convex polygon with corners `w_1, ..., w_d` in this order. The neighbours lie on the intersection of the sphere with a plane, that is, on a circle or, if the plane contains `v`, on a line; a line is impossible for the corners of a convex polygon. So `z` is a circle drawing of the boundary of `Q` (the sense is the same for all `v`, namely as seen from outside of `Q`).

*Part 1* is the last part of Section 3.

*Part 2.* The icosahedron has six zigzags. Each is a closed walk of length ten that avoids two opposite vertices and visits each of the other ten vertices once, and every vertex is avoided by exactly one zigzag. If the angles of the zigzags are `β_1, ..., β_6` with sum `β`, the condition at the vertices avoided by the `j`-th one is `β - β_j = 2π`. So all `β_j` are equal, and the solution is unique. The regular icosahedron is a circle drawing. Theorem 1 gives the claim.

*Part 3, at most one.* Let `v` and `u` be the two tips, `w_i` the neighbours of `v` and `u_i` the neighbours of `u`, numbered such that `S_i = w_i w_{i+1} u_i`. Let `F_i = w_i u_{i-1} u_i` and `Z_i = u u_i u_{i+1}`. These and the `T_i` are all triangles. We follow the angles `α_i` of `(v; T_i)` with the links and Lemma 2.

- From `(w_i; S_i) = α_{i+1}` across `w_i u_i`: `(u_i; F_i) = α_{i+1}`.
- From `(w_{i+1}; S_i) = α_{i-1}` across `w_{i+1} u_i`: `(u_i; F_{i+1}) = α_{i-1}`.
- Across `u_{i-1} u_i`, which belongs to `F_i` and `Z_{i-1}`: from the first line `(u_{i-1}; Z_{i-1}) = α_{i+1}`, and from the second line for `i - 1`, that is, `(u_{i-1}; F_i) = α_{i-2}`, we get `(u_i; Z_{i-1}) = α_{i-2}`.
- Across `u u_i`, which belongs to `Z_{i-1}` and `Z_i`: `(u; Z_i) = (u_i; Z_{i-1}) = α_{i-2}`, and `(u; Z_{i-1}) = (u_i; Z_i) = α_{i+2}`, that is, `(u; Z_i) = α_{i+3}`.

So `α_{i+3} = α_{i-2}` for all `i`: the sequence `α_i` has period `5` (and period `n`). Let `x_i` be the angle of `(w_i; F_i)`. Across `w_i u_i` we get `(u_i; S_i) = x_i`, and from there across `w_{i+1} u_i` we get `(w_{i+1}; F_{i+1}) = x_i`. So all `x_i` are equal to one number `x`. By Lemma 2 the condition at `w_i` is `α_{i-2} + α_{i-1} + α_i + α_{i+1} + x = 2π`. Comparing `i` and `i + 1` gives `α_{i-2} = α_{i+2}`, so the sequence has period `4` as well. So it is constant, `α_i = 2π/n` and `x = 2π(1 - 4/n)`. By Theorem 1 there is at most one drawing.

*Part 3, existence.* Take `v = ∞`, `u = 0`, `w_k = e^{2πik/n}` and `u_k = ρ e^{2πi(k+1/2)/n}` with `ρ = cos(2π/n)/cos(π/n)`. For `n >= 5` we have `0 < ρ < cos(π/n)`, because `cos(2π/n) = 2cos²(π/n) - 1 < cos²(π/n)`.

The neighbours of `∞` and of `0` lie on circles around `0`. The neighbours of `w_0` are `∞, w_1, w_{-1}, u_0, u_{-1}`; the four finite ones have the real part `cos(2π/n)`, so they lie on a line, a circle through `∞`. The map `z ↦ ρ e^{πi/n} / z` exchanges `0` with `∞` and the points `w_k` with the points `u_{-k}`, so the neighbours of `u_k` lie on circles as well.

It remains to see that the convex hull of these `2n + 2` points on the sphere has the right faces. Three of the points span a face if the circle through them has all other points strictly on one side. For `∞, w_k, w_{k+1}` this circle is the line through a side of the regular `n`-gon with corners `w_k`; the points `u_k` have absolute value `ρ < cos(π/n)`, which is the distance of the side from `0`, so they and `0` and the other `w_j` are on one side. For `w_k, w_{k+1}, u_k` let `C` be the circle through them. By symmetry its centre is on the line through `0` and `u_k`, and it lies farther out than `u_k` on this ray, because `w_k` and `w_{k+1}` have the coordinate `cos(π/n) > ρ` in the direction of the ray. So the disc of `C` touches the disc `|z| <= ρ` from outside in `u_k`. Hence `0` and all `u_j` with `j ≠ k` are outside of `C`, and so is `∞`. The circle `C` meets the unit circle only in `w_k` and `w_{k+1}`. The arc between them that contains all other `w_j` also contains the point of the unit circle opposite to the direction of `u_k`, which is outside of `C`, since the disc of `C` meets the line through `0` and `u_k` only on the side of `u_k`. So all other `w_j` are outside of `C`. The other triangles are the images of these under the map above. The triangles `T_i, S_i, F_i, Z_i` form a closed surface, so they are all the faces. ∎

## 6. Proof of Theorem 4

Let `d = d(v) >= 5` and let all vertices at distance `1` and `2` from `v` have degree `6`. We use the notation of Section 3. All indices are modulo `d`. Since `w_i` has degree `6`, its neighbours in cyclic order are `v, w_{i-1}, u_{i-1}, t_i, u_i, w_{i+1}` with one more neighbour `t_i`. (Vertices with different names may coincide; we only walk around single vertices. No `w_i`, `u_i`, `t_i` is `v`, so all of them have degree `6`.) Let `P_i = w_i t_i u_i` and `Q_i = w_i t_i u_{i-1}`, and let `p_i`, `q_i` be the angles of `(w_i; P_i)` and `(w_i; Q_i)`. By Lemma 2 the condition at `w_i` is

(1) `α_{i-2} + α_{i-1} + α_i + α_{i+1} + p_i + q_i = 2π`.

*The corners at `u_i`.* The triangles `S_i, P_i, Q_{i+1}` contain `u_i`. Across `w_i u_i`: `(u_i; S_i) = p_i` and `(u_i; P_i) = (w_i; S_i) = α_{i+1}`. Across `w_{i+1} u_i`: `(u_i; Q_{i+1}) = (w_{i+1}; S_i) = α_{i-1}`. As `u_i` has degree `6`, there are three more triangles at `u_i`: `R_i` next to `P_i` across `u_i t_i`, `R'_i` next to `Q_{i+1}` across `u_i t_{i+1}`, and `M_i` between `R_i` and `R'_i`. Across `w_i t_i`, which belongs to `P_i` and `Q_i`, we get `(t_i; P_i) = q_i` and `(t_i; Q_i) = p_i`. So `(u_i; R_i) = (t_i; P_i) = q_i` and `(u_i; R'_i) = (t_{i+1}; Q_{i+1}) = p_{i+1}`. Let `m_i` be the angle of `(u_i; M_i)`. The condition at `u_i` is

(2) `p_i + α_{i+1} + α_{i-1} + q_i + p_{i+1} + m_i = 2π`.

*The corners at `t_i`.* The triangles `P_i, Q_i, R_i, R'_{i-1}` contain `t_i`, with the angles `(t_i; P_i) = q_i`, `(t_i; Q_i) = p_i`, `(t_i; R_i) = (u_i; P_i) = α_{i+1}` and `(t_i; R'_{i-1}) = (u_{i-1}; Q_i) = α_{i-2}`. As `t_i` has degree `6`, there are two more triangles at `t_i`: `N_i` next to `R_i`, and `N'_i` next to `R'_{i-1}`. Let `R_i = u_i t_i y_i`. Across `u_i y_i`, which belongs to `R_i` and `M_i`, we get `(y_i; R_i) = (u_i; M_i) = m_i`, and across `t_i y_i`, which belongs to `R_i` and `N_i`, we get `(t_i; N_i) = (y_i; R_i) = m_i`. In the same way, on the other side of `u_{i-1}`, `(t_i; N'_i) = (u_{i-1}; M_{i-1}) = m_{i-1}`. The condition at `t_i` is

(3) `q_i + p_i + α_{i+1} + α_{i-2} + m_i + m_{i-1} = 2π`.

*Sum.* Let `A = 2π`, `p`, `q`, `m` be the sums of the `α_i`, `p_i`, `q_i`, `m_i` over all `i`. Adding (1), (2), (3) over `i` gives

`4A + p + q = 2πd`, `2A + 2p + q + m = 2πd`, `2A + p + q + 2m = 2πd`.

Moreover `p_i = (u_i; S_i)`, and across `w_{i+1} u_i` also `(u_i; S_i) = (w_{i+1}; Q_{i+1}) = q_{i+1}`. So `p = q`. The first equation gives `p = πd - 2A`, the third then gives `m = πd - A - p = A`, and the second becomes `2A + 3πd - 6A + A = 2πd`, that is, `πd = 3A = 6π`. So `d = 6`.

*The two applications.* If one vertex of a triangulation of the plane has degree different from `6` and all others have degree `6`, the theorem excludes a circle drawing for degree at least `5`, and for degree `3` or `4` Section 3 does, because the triangulation would be a finite one. On a geodesic dome all degrees are `5` or `6`; if the vertices of degree `5` have distances at least `3`, all vertices at distance `1` and `2` from one of them have degree `6`. ∎

**A numerical check, not part of the proof.** The script `research/artifacts/op-rings/six_neighbours_check.py` takes ten values of `δ` between `-59°` and `59°` and `49` points of the lattice for each. In all cases the images of the six neighbours lie on a circle of radius `1`, up to rounding, and go once around the image of the point, in the right order. For the capped antiprisms with `n = 5, ..., 12` it confirms that the five neighbours of every `u_k` lie on a circle. It does not test Theorem 1, Theorem 4 or the uniqueness statements. The picture on the page of the theorem was drawn by the same script.
