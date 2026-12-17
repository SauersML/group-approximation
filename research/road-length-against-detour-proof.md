---
rg: 2
id: road-length-against-detour-proof
kind: route
title: "Lonely pairs of towns cannot share the well-directed half of their routes; parallel roads with gentle ramps, copied at smaller scales, reach the same order"
target: road-length-against-detour
requires: []
---

Notation: `d ≥ 2` is fixed, `0 < ε ≤ 1`,

`θ = √ε`, `K = θ^(-(d-1))`, and `ℓ` is defined by `ℓ^d = K`.

So `ℓ · (θℓ)^(d-1) = 1`: a tube of length `ℓ` and radius `θℓ` has volume of order 1. The target is `Λ = Kℓ = ℓ^(d+1) = ε^(-(d^2-1)/(2d))`. `C, c > 0` are constants that depend only on `d` and may change from line to line. "Network", "stretch", `L(P,s)` are as on the claim page.

## 1. What a short route looks like

Part (ii) of the next lemma is, with another constant, Lemma 3 of S. Bhore and C. D. Tóth, *On Euclidean Steiner (1+ε)-spanners* (STACS 2021, arXiv:2010.02908), and Lemma 4 of their paper arXiv:2206.09648. The idea of Lemma 2, that the well-directed halves for different pairs are disjoint when no other points are near, is from the proof of their Theorem 1.

**Lemma 1.** Let `a ≠ b`, `D = |ab|`, and let `γ` be a polygonal path from `a` to `b` of length at most `(1+ε)D`. Then

* (i) every point of `γ` has distance at most `θD` from the line `ab`;
* (ii) the part of `γ` on which the direction of travel makes an angle less than `πθ` with `b-a` has length at least `D/2`.

*Proof.* (i) `γ` lies in the ellipsoid with foci `a, b` and long axis `(1+ε)D`. Its short half-axis is `(D/2)√(2ε+ε^2) ≤ (D/2)√(3ε) ≤ θD`.

(ii) Let `φ` be the angle at a point of `γ`. The integral of `cos φ` along `γ` is `D`, so the integral of `1 - cos φ` is at most `εD`. For `0 ≤ φ ≤ π` we have `1 - cos φ ≥ 2φ^2/π^2`, which is at least `2ε` where `φ ≥ πθ`. So that part has length at most `D/2`, while `γ` has length at least `D`. ∎

## 2. Lower bound for random points (item 2)

Let `r = δℓ` with a small `δ = δ(d) ≤ 1` chosen below. For `a ≠ b` put

`U(a,b) = { x : |x-a| ≤ 8r, dist(x, line ab) ≤ 30θr }`.

Its volume is at most `16r · C(30θr)^(d-1) = C δ^d ℓ (θℓ)^(d-1) = C δ^d`. Choose `δ` so that this is at most 1.

Call an unordered pair `{a,b}` of points of `P` **lonely** if `r ≤ |ab| ≤ 2r` and `U(a,b)` (for one naming of the two points) contains no point of `P` except `a` and `b`.

**Lemma 2.** Every network on `P` with stretch at most `1+ε` has length at least `r/2` times the number of lonely pairs.

*Proof.* Write the network as a union of finitely many segments that meet only in end points. For a lonely pair `p = {a,b}` take a shortest route `γ_p`; it is a simple path of length at most `(1+ε)|ab| ≤ 4r`. Let `G_p` be its part from Lemma 1(ii), of length at least `r/2`. We show that for lonely pairs `p ≠ q` the sets `G_p` and `G_q` share no piece of positive length. This proves the lemma.

Suppose they do, let `q = {a',b'}`, and let `x` be an inner point of a common piece. The lines `ab` and `a'b'` both make an angle less than `πθ` with that piece, so they make an angle less than `2πθ` with each other. By Lemma 1(i), `x` has distance at most `2θr` from both lines. Since `|x-a'| ≤ 4r`, we can write `a' = x + t e' + y` with `e'` the unit vector along `a'b'`, `|t| ≤ 4r`, `|y| ≤ 2θr`. The point `x + t e'` has distance at most `2θr + 4r · 2πθ` from the line `ab`. So

`dist(a', line ab) ≤ (4 + 8π)θr < 30θr`, and `|a'-a| ≤ |a'-x| + |x-a| ≤ 8r`.

The same holds for `b'`. So `a', b'` lie in `U(a,b)`, hence `{a',b'} = {a,b}`, a contradiction. ∎

Now let `P` consist of `n` independent uniform points in a cube `Q` of volume `n` with side at least `8r`. For two of the points, the first one is in the concentric cube of half the side with probability `2^(-d)`; given this, the second one is at distance between `r` and `2r` with probability `c r^d/n`; given both, none of the other `n-2` points is in `U` with probability at least `(1-1/n)^(n-2) ≥ 1/e`. So the mean number of lonely pairs is at least `c n r^d`. By Lemma 2 the mean of `L(P,1+ε)` is at least

`c n r^(d+1) = c δ^(d+1) ℓ^(d+1) n = c' Λ n`.

This is item 2 for the mean, with `n_0(ε) = max(2, (8r)^d)`. ∎

**With high probability** (remark of the referee). Divide space into cells of diameter at most `θr`. If `{a,b}` is lonely, then `U(a,b)` contains all points within `θr` of `a` or of `b`, so no cell with `a` or `b` contains another point of `P`. So the number of lonely pairs in a ball of radius `20r` is at most a number `B = B(ε,d)`, whatever `P` is. Moving one point of `P` changes only pairs near its old and its new place, hence the number of lonely pairs by at most `4B`. By McDiarmid's inequality this number is at least half its mean with probability at least `1 - exp(-c(ε) n)`, and Lemma 2 gives the bound for `L(P,1+ε)`.

## 3. Lower bound for the grid (item 4)

Let `d = 2`, `P` the `n × n` piece of `Z^2`, `ε ≤ ε_0`, and consider pairs `{a, a+v}` with `v` primitive and `r ≤ |v| ≤ 2r`. If a lattice point `z` in `U(a,a+v)` is not on the line of the pair, then

`1 ≤ |det(v, z-a)| = |v| dist(z, line) ≤ 2r · 30θr = 60δ^2 ℓ^2 θ = 60δ^2`,

which is false for small `δ`. So all lattice points of `U` are on the line. As in Lemma 2, if the good parts of the routes of two such pairs `p`, `q` share a piece, then both points of `q` are lattice points in `U(p)`, hence on the line of `p`. As `q` is primitive, it is a translate of `p` by a multiple `kv`, and `|kv| ≤ 8r` gives `|k| ≤ 8`. So each piece of road is in at most 17 good parts, and the length is at least `r/34` times the number of pairs. The number of primitive vectors with `r ≤ |v| ≤ 2r` is at least `c r^2` for `r ≥ C`. For `n ≥ Cr` there are at least `c n^2 r^2` pairs, so the length is at least `c n^2 r^3 = c' ε^(-3/4) n^2`. For `ε_0 < ε ≤ 1` the trivial bound `c n^2` for a connected network is enough. The upper bound in item 4 is item 1. ∎

## 4. A system of roads for one direction

From here on `θ ≤ θ_0 = 1/(4d)`. This is enough for item 1: for larger `ε` use the network for `θ_0^2` and change the constant.

Let `u` be a unit vector, `h > 0`, and `s = θh`. Complete `u` to an orthonormal basis `f_1, ..., f_(d-1), u`. For `m ∈ Z^(d-1)` and `q ∈ Z` let `(m,q)` be the point `s Σ m_j f_j + qh u`. The system `S(u,h)` consists of

* the **lines** through `(m,0)` in direction `u`, for all `m`;
* the **ramps** from `(m,q)` to `(m ± e_j, q+1)`, for all `m, q, j` and both signs.

A ramp has length `h√(1+ε)`, and its angle with `u` has tangent `θ`.

**Cost.** Let `A ≥ h`. The parts of the lines inside a cube of side `A`, together with all ramps that meet the cube, have total length at most `C A^d s^(-(d-1))`. Indeed, at most `C(A/s)^(d-1)` lines are involved, each with length `CA`, and on each at most `C A/h` levels `q` with `2(d-1)` ramps of length at most `2h`.

**Access.** For a point `a` with height `t = a·u` choose `(m,q)` with `s m` nearest to the orthogonal part of `a` and `h ≤ qh - t < 2h`, and join `a` to `(m,q)`. The orthogonal shift is at most `s√(d-1)/2`, so the tangent of the angle with `u` is at most `θ√d`, and the length is at most `Ch`. In the same way join `a` to a point `(m,q')` below it, with `h ≤ t - q'h < 2h`.

**Lemma 3.** Let `κ = 1/(8d)`. Let `D = |ab| ≥ 8dh`, let the angle between `b-a` and `u` be at most `κθ`, and let `a` and `b` have their access roads to `S(u,h)`. Then there is a route from `a` to `b` of length at most `(1 + dε/2) D` that stays within distance `D/(2√d)` of the segment `ab`.

*Proof.* Let `T = (b-a)·u`, so `0.9 D ≤ T ≤ D`. Let `(m,q)` be the upper access point of `a` and `(m',q')` the lower access point of `b`. Then `(q'-q)h ≥ T - 4h`. The orthogonal parts of `a` and `b` differ by at most `κθD`, so `|m-m'| ≤ κD/h + √(d-1)` in the Euclidean norm, and in the `ℓ^1` norm

`‖m-m'‖_1 ≤ √(d-1) (κD/h + √(d-1)) ≤ D/(8h) + d ≤ 0.9 D/h - 4 ≤ q'-q`.

The third inequality holds because `0.775 · D/h ≥ 6.2 d ≥ d+4`. So we can go from `a` to `(m,q)`, then take `‖m-m'‖_1` ramps, each one step nearer to `m'` and one level higher, then follow the line of `m'` up to `(m',q')`, and go from there to `b`. Each piece of this route goes forward in direction `u`, at an angle with tangent at most `θ√d`. So the length is at most `T√(1+dε) ≤ (1+dε/2)D`. The route stays between the heights of `a` and `b`, and its orthogonal distance from `a` is at most `θ√d D`; so it stays within `2θ√d D ≤ D/(2√d)` of the segment `ab`. ∎

**Directions.** Let `V` be a finite set of unit vectors such that every unit vector makes an angle of at most `κθ` with some `u ∈ V`, and `|V| ≤ C θ^(-(d-1)) = CK`.

## 5. Upper bound for every configuration (item 1)

Let `P` be a set of `n` points in a cube `Q` of side `σ = n^(1/d)`. We build a network in which every pair has stretch at most `1 + dε/2`; this gives item 1 after changing `ε` by a constant factor.

**Pairs at distance at least `8dℓ`.** If there are any, then `√d σ ≥ 8dℓ`, so `σ ≥ ℓ`. Take `S(u,ℓ)` for all `u ∈ V`, as far as it meets the concentric cube of side `3σ`, and the access roads of all points of `P` to all these systems. By Lemma 3 these pairs have good routes. Since `D ≤ √d σ`, the routes stay within `σ/2` of `Q`, hence in the larger cube. The cost is at most

`|V| · C n (θℓ)^(-(d-1)) + n |V| · Cℓ ≤ C n K^2 ℓ^(-(d-1)) + C n K ℓ = 2C n Λ`,

since `K = ℓ^d`.

**Closer pairs.** For `i = 0, 1, 2, ...` let `h = h_i = 2^(-i-1) ℓ` and treat the pairs with `8dh ≤ |ab| < 16dh`. These ranges cover all distances below `8dℓ`, and only finitely many of them occur in `P`. Divide `R^d` into cubes `R` of side `16dh`. Let `R*` be the union of the `3^d` cubes that touch `R` (with `R`), and `R**` the concentric cube of five times the side of `R`. If `a ∈ R` then `b ∈ R*`. Let `R` contain at least one point of `P`.

* *Few points:* `|P ∩ R*| ≤ K`. Join each `a ∈ P ∩ R` directly to each `b ∈ P ∩ R*` with `|ab| < 16dh`. The cost is at most `|P ∩ R| · K · 16dh`.
* *Many points:* `|P ∩ R*| > K`. Take the parts of `S(u,h)`, `u ∈ V`, that meet `R**`, and the access roads of all points of `P ∩ R*`. By Lemma 3 all pairs in question with `a ∈ R` have good routes; these stay within `16dh + 8dh` of `R`, hence in `R**`. The cost is at most `CK · h^d (θh)^(-(d-1)) + |P ∩ R*| · CK · h = CK^2 h + CK h |P ∩ R*| ≤ 2CK h |P ∩ R*|`.

Each point of `P` is in `R*` for `3^d` cubes `R`. So the cost for one `i` is at most `C n K h_i`, and the sum over `i` is at most `C n K ℓ = C n Λ`. ∎

Scaling by `n^(-1/d)` gives the form for the unit cube: `n` points in `[0,1]^d` have a network with stretch at most `1+ε` and length at most `C ε^(-(d^2-1)/(2d)) n^(1-1/d)`.

## 6. Graph networks on random points (item 3)

Let `P` be a Poisson process of rate 1 in `R^d` and `ε ≤ 1/2`. Choose circular cones `C_1, ..., C_M` with apex 0 that cover `R^d`, with `M ≤ CK`, such that two vectors in one cone make an angle of at most `θ`, and such that each cone contains a circular cone of half-angle `cθ`. For `R > 0` the set `{ x ∈ C_i : R/2 ≤ |x| ≤ R }` has volume at least `c R^d θ^(d-1) = c (R/ℓ)^d`, and `C_i ∩ {|x| ≤ 8R}` has volume at most `C (R/ℓ)^d`.

For `z ∈ P` let `R_i(z)` be the smallest `R` in `{ℓ, 2ℓ, 4ℓ, ...}` such that `z + C_i` contains a point of `P` at distance between `R/2` and `R` from `z`. Join `z` to **all** points of `P` in `z + C_i` at distance at most `8R_i(z)`, for each `i`.

**Cost.** For `j ≥ 1` the event `R_i(z) = 2^j ℓ` has probability at most `exp(-c 2^(jd))`, because the shell before was empty. On this event the roads from `z` in this cone have total length at most `8 · 2^j ℓ · N`, where `N` is a Poisson variable with mean at most `C 2^(jd)`. By the Cauchy–Schwarz inequality the mean length for one cone is at most `Σ_(j ≥ 0) exp(-c 2^(jd)/2) · C 2^j ℓ · 2^(jd) + Cℓ ≤ Cℓ`. With `M ≤ CK` cones this is `CKℓ = CΛ` per point.

**Stretch.** Let `w, z ∈ P` be different. We walk from `w_0 = w` to `z`. Suppose that we are at `w_k ≠ z`, let `D = |z - w_k|`, let `C_i` be a cone with `z ∈ w_k + C_i`, and let `R = R_i(w_k)`. If `D ≤ 8R`, there is a direct road to `z`. Otherwise go to a point `w_(k+1) ∈ P` in `w_k + C_i` at a distance `ρ` between `R/2` and `R`. Then `ρ ≤ D/8`, the angle `φ` between the step and `z - w_k` is at most `θ`, and

`|z - w_(k+1)|^2 = (D-ρ)^2 + 2Dρ(1 - cos φ) ≤ (D-ρ)^2 + Dρε`,

so `|z - w_(k+1)| ≤ D - ρ + Dρε/(2(D-ρ)) ≤ D - (1-ε)ρ`. The distance to `z` goes down by at least `(1-ε)ρ ≥ ℓ/4` in each step, so the walk ends. The sum of all steps is at most `|z-w|/(1-ε) ≤ (1+2ε)|z-w|`. Changing `ε` by the factor 2 gives item 3. ∎

A graph network is also a network with junctions, with the same length and at most the same stretch. So by section 2 (applied to the points in a large cube, where the boundary plays no role for lonely pairs in its inner half) the order in item 3 is the best possible.
