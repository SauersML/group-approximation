---
rg: 2
id: least-road-for-nearly-straight-random-networks-proof
kind: route
title: "An odd number N of coalescing trees with equally spaced directions: the curve from one point meets the curve from the other, and this gives compatible routes with detour of order N^(-2) and road length of order N^(3/2)"
target: least-road-for-nearly-straight-random-networks
requires: [six-answers-on-scale-invariant-road-networks, road-networks-have-one-or-two-infinite-road-systems]
---

Let `N ≥ 3` be odd, `φ = π/N` and `ε = φ/4`. Angles are taken modulo `2π`, and indices `m` modulo `2N`. For each `m` let `C_m` be the closed cone of all vectors `≠ 0` whose angle differs from `mφ` by at most `ε`. The cones `C_m` are disjoint, and `C_(m+N) = -C_m`. As `N` is odd, `m` and `m + N` have different parity. **There is one tree for each even `m`,** so `N` trees.

## 1. The trees

**1.1 Lines.** Fix an even `m`. Let `p`, `q` be the unit vectors with angles `mφ - ε` and `mφ + ε`, and use the coordinates `x p + y q`. Take a random dyadic grid: `V_j = X_j + 2^j Z`, `j ∈ Z`, with `V_(j+1) ⊂ V_j` for all `j` and `X_j` uniform on `[0,2^j)`, and an independent copy `(W_j)`. The *`q`-lines* are the lines `x = a`, `a ∈ ∪V_j`; the *`p`-lines* are the lines `y = b`, `b ∈ ∪W_j`. The *level* of a line is the largest `j` with `a ∈ V_j` or `b ∈ W_j`; almost surely it is finite for all lines. The *rank* of a `p`-line of level `j` is `2j`, that of a `q`-line of level `j` is `2j+1`. So two lines that cross have different ranks. For each `j` the lines of level `≥ j` cut the plane into rhombi of side `2^j`, the *`j`-rhombi*, and each of them consists of four `(j-1)`-rhombi.

The grids of different `m` are independent. We call a point *generic* if it lies on no line of any tree. A fixed point is almost surely generic, and so are all points of an independent Poisson process.

**1.2 Curves.** *Rule for travellers:* on a line, go forward (in the direction `p` or `q`), and at each crossing go on along the line of the higher rank. So from each point on a line there is exactly one curve, and two curves that share a point agree from this point on. On a line of level `j` one meets a line of level `> j` after a distance of at most `2^(j+1)`. So the ranks along a curve increase without end. Two successive turns on lines of level `≥ j` have distance at least `2^j`, so the curve has infinite length.

Let `z` be generic, `Q_j(z)` the `j`-rhombus that contains it, and `c_j(z)` the corner of `Q_j(z)` with the largest coordinates.

*The curve from `c_j(z)` passes through `c_(j+1)(z)`.* Let `Q = Q_(j+1)(z)`. If `c_j(z) ≠ c_(j+1)(z)`, then `c_j(z)` is the centre of `Q` or the midpoint of one of the two sides that end in `c_(j+1)(z)`. These sides lie on lines of level `≥ j+1`, and all lines that cross them in their interior have level `≤ j`. So from a midpoint the curve goes along the side to `c_(j+1)(z)`. In the centre two lines of level `j` cross. The curve follows the `q`-line to the midpoint of a side; in between it only crosses `p`-lines of level `< j`. Then it goes along this side to `c_(j+1)(z)`.

As `c_j(z) → z` for `j → -∞`, the union of these curves over all `j ∈ Z`, together with `z`, is one curve that starts in `z`. We call it `b_m(z)`. It has these properties.

* (a) If `v` comes after `u` on `b_m(z)`, then `v - u ∈ C_m`. The curve goes to infinity.
* (b) If `b_m(z)` and `b_m(z')` share a point, then they agree from this point on.
* (c) The points on `b_m(z)` whose distance from `z` along the curve is at least `2^(j+1)` lie on lines of level `≥ j`. For up to `c_j(z)` the curve has length less than `2^(j+1)`, since both coordinates grow by less than `2^j`, and both lines through `c_j(z)` have level `≥ j`.
* (d) Curves from two different trees have at most one point in common. For `C_m ∪ -C_m` and `C_n ∪ -C_n` are disjoint if `m ≠ n` are even, because `n ≠ m + N`.

## 2. The routes

**2.1 Definition.** Let `z ≠ z'` be generic, `m` an index, `e` the even and `o` the odd one of `m`, `m+1`. A *route of type `m`* from `z` to `z'` is a path that follows `b_e(z)` from `z` to a point `w` and then `b_(o+N)(z')` backwards from `w` to `z'`. (`o + N` is even.) Its *first leg* goes from `z` to `w`, with `w`; its *second leg* is the rest. By (a) differences of successive points lie in `C_e` on the first leg and in `C_o` on the second. By (d) `w` is the only common point of the two curves, so the path is simple. The reverse path is a route of type `m + N` from `z'` to `z`: its first leg follows `b_(o+N)(z')`, and its second leg follows `b_e(z)` backwards, where `e = (e+N) + N`.

**2.2 Existence.** *Between any two generic points `z ≠ z'` there is a route of some type.* The `N` curves `b_e(z)`, `e` even, have only `z` in common, by (a). They cut the plane into `N` open sectors. As `z'` lies on none of these curves, it lies in one sector `W`, say between `b_(o-1)(z)` and `b_(o+1)(z)`, `o` odd. Let `u` be the unit vector with angle `oφ`. The sector lies in the cone of the vectors at `z` that have an angle of at most `φ + ε ≤ 5π/12` with `u`. So `(x-z)·u ≥ 0` for `x ∈ W`. On the curve `b_(o+N)(z')`, whose directions lie in `-C_o`, the product `(x-z)·u` goes to `-∞`. So this curve leaves `W`. Let `w` be its first point on the boundary of `W`. It is not `z`, since `z` is generic, so it lies on `b_(o-1)(z)` or on `b_(o+1)(z)`. This gives a route of type `o-1` or `o`.

**2.3 Agreement.** *If two routes `R`, `R'` between generic points have two common points `s ≠ t`, then they agree between `s` and `t`.*

We orient both routes so that `s` comes before `t`. Let `m`, `m'` be their types, and `w`, `w'` the points where the legs meet. Let `K_m` be the closed cone of the vectors with angles in `[mφ - ε, (m+1)φ + ε]`. It is convex, so `t - s ∈ K_m ∩ K_(m')`. As `2N ≥ 6`, this is empty unless `m' - m ∈ {-1,0,1}`, and `K_m ∩ K_(m+1) = C_(m+1)`. A generic point lies on a route only as an end point. So if `s` or `t` is an end of one route, it is an end of the other route too, and (b) holds for the curves that start there.

*Case `m' = m`.* The first legs lie in the same tree, and so do the second legs.

* *`s` lies on both first legs.* Let `β` be the common curve from `s` on. If `t` lies on both first legs, both routes follow `β` from `s` to `t`. If `t` lies on both second legs, the two curves backwards along the second legs share `t`, so they agree from `t` on. Let `γ` be this common curve. Then `w` and `w'` lie on `β` and on `γ`, so `w = w'` by (d), and the routes agree. If `t` lies on the first leg of `R` and on the second leg of `R'`, then `t` and `w'` both lie on `β` and on the curve of the second leg of `R'`. So `t = w'` by (d), but `w'` belongs to the first leg, a contradiction. In the same way with `R` and `R'` exchanged.
* *`s` lies on the second leg of `R`.* Then so does `t`, and `t - s ∈ C_o`. If `t` was on the first leg of `R'`, then `s` too, and `t - s ∈ C_e`, a contradiction. So `t` lies on both second legs. Let `γ` be the common curve from `t` on; it contains `s` and `w'`. If `s` is on the second leg of `R'`, both routes follow `γ` backwards from `s` to `t`. If `s` is on the first leg of `R'`, then `s` and `w'` lie on the curve of this leg and on `γ`, so `s = w'`, and the same holds.
* The remaining case, `s` on the second leg of `R'`, is the last one with `R` and `R'` exchanged.

*Case `m' = m + 1`, `m + 1` odd.* (`m' = m - 1` is the same with `R` and `R'` exchanged.) Now `t - s ∈ C_(m+1)`. The first legs have directions in `C_m` and `C_(m+2)`, and both second legs are in the tree with index `m+1+N`. If `t` was on a first leg, then `s` too, and `t - s` would be in `C_m` or `C_(m+2)`. So `t` lies on both second legs. Let `γ` be the common curve from `t` on. It contains `w` and `w'`. Suppose `s` is not on `γ`. Then `s` lies on both first legs, before `w` and before `w'`, so `s ∈ w - C_m` and `s ∈ w' - C_(m+2)`. But these two sets lie on different sides of `γ`, see 2.4. So `s ∈ γ`. If `s` lies on a first leg, then `s` is equal to `w` or `w'`, by (d). So both routes follow `γ` backwards from `s` to `t`.

*Case `m' = m + 1`, `m + 1` even.* Again `t - s ∈ C_(m+1)`. Both first legs are in the tree with index `m+1`, and the second legs have directions in `C_m` and `C_(m+2)`. If `s` was on a second leg, then `t` too, and `t - s` would be in `C_m` or `C_(m+2)`. So `s` lies on both first legs. Let `β` be the common curve from `s` on. It contains `w` and `w'`. If `t` is not on `β`, then `t ∈ w + C_m` and `t ∈ w' + C_(m+2)`, on different sides of `β`, a contradiction. So `t ∈ β`, and as before both routes follow `β` from `s` to `t`. QED

**2.4 Sides.** Extend `β` (or `γ`) by a ray backwards from its first point, in the direction of its axis. In orthogonal coordinates with the axis `(m+1)φ` as first axis this is the graph of a function with Lipschitz constant at most `tan ε`. The vectors of `C_m` have angles in `[-φ-ε, -φ+ε]` to the axis, those of `C_(m+2)` have angles in `[φ-ε, φ+ε]`. Here `φ - ε > ε` and `φ + ε < π/2`. So for a point `w` on the graph all of `w + C_m` lies strictly below the graph and all of `w + C_(m+2)` strictly above it, and `w - C_m` lies above and `w - C_(m+2)` below.

**2.5.** By 2.3 two routes between the same points `z`, `z'` are equal, because they share `z` and `z'`. So there is exactly one, and we call it `R(z,z')`. It is the same path if we start from `z'`. All these routes are compatible.

## 3. The network is a SIRSN

The law of the grids is invariant under translations, and under the scaling by 2, which raises all levels by 1. Now rotate the plane by a uniform angle and scale it by `2^U`, `U` uniform on `[0,1]`, all independent. The law of the network becomes invariant under translations, rotations and scalings. The routes depend measurably on their end points and the randomness.

**3.1 Length.** All directions on a route of type `m` differ from the angle `(m + 1/2)φ` by at most `φ/2 + ε = 3φ/4`. So

`len R(z,z') ≤ |z - z'| / cos(3φ/4)`  for all `z`, `z'`.

With `x = 3π/(4N) ≤ π/4` we have `1/cos x - 1 = 2 sin^2(x/2)/cos x ≤ x^2/√2 ≤ 4/N^2`. So `1 ≤ D_1 ≤ 1 + 4/N^2`. As the routes use only finitely many directions before the random rotation, `D_1 > 1` almost surely.

**3.2 Density of large lines.** Before the final scaling the lines of level `≥ j` of one tree have length `2·2^j` in each `j`-rhombus, and its area is `4^j sin(φ/2)`. As `sin(φ/2) = sin(π/(2N)) ≥ 1/N`, the lines of level `≥ j` of all `N` trees together have length at most `2N^2 2^(-j)` per unit area.

**3.3 Major roads.** *`p(1) ≤ 8N^2`.* Let `v` be a point on `R(z,z')` with distance more than 1 from `z` and `z'` after the final scaling. Before it, the distances are more than `2^(-U) ≥ 1/2`. The point `v` lies on a curve from `z` or on one from `z'`, so by (c) with `j = -2` it lies on a line of level `≥ -2`. These lines have length at most `8N^2` per unit area, and the scaling by `2^U ≥ 1` divides this by `2^U`.

So the network is a SIRSN.

## 4. The length `ℓ`

*`ℓ ≤ 6 N^(3/2)`.* Let `Ξ` be an independent Poisson process of rate 1 and `S` the union of the routes between its points. Let `D > 0`. Each point of `S` lies on a curve `b_e(ξ)` with `ξ ∈ Ξ`. The parts of these curves up to length `D` have length `D` each, and there are `N` for each `ξ`. By translation invariance their mean length per unit area is at most `ND`. The other points of `S` have distance more than `D` from `ξ` along the curve, before the final scaling more than `D 2^(-U)`. Let `j` be the largest integer with `2^(j+1) ≤ D 2^(-U)`. Then `2^j > D 2^(-U)/4`, and by (c) these points lie on lines of level `≥ j`. By 3.2 their length per unit area is at most `2N^2 · 4 · 2^U/D` before the final scaling and `8N^2/D` after it. So `ℓ ≤ ND + 8N^2/D`. For `D = √(8N)` this is `2√8 · N^(3/2) < 6N^(3/2)`.

## 5. Parts 1 and 2 of the theorem

Let `0 < α ≤ 4/9` and let `N` be the smallest odd integer `≥ 2/√α`. Then `N ≥ 3`, and `N ≤ 2/√α + 2 ≤ (10/3)/√α`. The network has `E D_1 = 1 + a` with `0 < a ≤ 4/N^2 ≤ α`. By section 4 `ℓ ≤ 2√8 (10/3)^(3/2) α^(-3/4) ≤ 35 α^(-3/4)`, and by 3.3 `p(1) ≤ 8 · (100/9)/α ≤ 90/α`.

*Exactly `1 + α`.* Let `1 + b` be the value of `E D_1` for `N = 3`. By 3.1 `0 < b ≤ √2 - 1 < 4/9`. Let `α < α_1 = b`. Take the network above with probability `1 - t` and the one for `N = 3` with probability `t`, where `(1-t)a + tb = α`. This is again a SIRSN: Aldous's axioms are conditions on the laws of finitely many routes and on the means `E D_1`, `ℓ` and `p(1)`, and they pass to a mixture by an independent coin. Ergodicity is not among them. In the mixture `E D_1 = 1 + α`, and `ℓ` and `p(1)` are averages too. For `N = 3` they are at most `30` and `72`, which is less than `35 α^(-3/4)` and `90/α`. So the bounds stay true.

This proves part 1 and the upper bound in part 2. The lower bound is section G of `six-answers-on-scale-invariant-road-networks-proof`.

## 6. Part 3: a lower bound for `p(1)`

Let a SIRSN have `E D_1 = 1 + α`, `0 < α ≤ 1/36`. Let `h = 11√α` and `δ = α/4`. The dense Poisson sample that defines `E_1` has points in each disc. For `k ∈ Z` let `ξ_k`, `ξ'_k` be the first points of the sample in the discs of radius `δ` about `(-2,kh)` and `(2,kh)`, and `R_k` their route. The points are independent of the network, so `len R_k/|ξ_k - ξ'_k| - 1` has mean `α`, and with probability at least 1/2 it is at most `2α`. Suppose this happens. Then `len R_k ≤ (1+2α)(4+2δ) ≤ 4 + 9α`.

* *`R_k` stays near the segment.* Let `v` be a point of `R_k` with vertical distance `d` from the line `y = kh`. The sum of its distances from `(±2,kh)` is at least `2√(4+d^2)`. So `2√(4+d^2) ≤ 4 + 9α + 2δ ≤ 4 + 10α`, and `d^2 ≤ 20α + 25α^2 ≤ 25α`. As `h > 10√α`, these routes lie in disjoint strips for different `k`.
* *It is mostly nearly horizontal.* Let `θ` be the angle between the route and the horizontal. The integral of `|cos θ|` along `R_k` is at least `4 - 2δ`. So the integral of `1 - |cos θ|` is at most `9α + 2δ ≤ 10α`. Let `ψ = 6√α ≤ 1`. Then `1 - cos ψ ≥ (ψ^2/2)(1 - ψ^2/12) ≥ 16α`. So the part of `R_k` with an angle of more than `ψ` has length at most `10/16`. It covers at most the measure `5/8` of the values `x ∈ [-3/4,3/4]`. For all other `x` in this interval, a set of measure at least `7/8`, so more than half of the interval, `R_k` crosses the vertical line at `x` with an angle of at most `ψ` to the horizontal. These crossings have distance at least `5/4 - δ > 1` from both ends. So they belong to `E_1`.

So for a uniform `x ∈ [-3/4,3/4]` the vertical line at `x` has, for each `k`, with probability at least `1/4` such a crossing in the strip of `k`. The mean number of these crossings per unit length of the line is at least `1/(4h) = 1/(44√α)`. On the other hand `E_1` is invariant under translations and rotations. So the mean number of crossings per unit length with an angle of at most `ψ` to the normal of the line is `(p(1)/π) ∫_(-ψ)^ψ cos θ dθ ≤ 2 p(1) ψ/π = 12√α p(1)/π`. Hence `p(1) ≥ π/(528 α) ≥ 1/(170 α)`. QED

## 7. Side result: `N` geodesics to infinity

*In the network of sections 1 to 3 exactly `N` infinite paths from 0 are limits of routes from 0 to points of a Poisson process of rate 1. They are the curves `b_e(0)`, `e` even.*

Let `ξ_n → ∞` be points of the process for which the routes `R(0,ξ_n)` converge to an infinite path. We may assume that all first legs use the same curve `b_e(0)`. If the points `w_n` where the legs meet go to infinity, the limit is `b_e(0)`. If not, infinitely many `w_n` lie in one bounded set. They lie on the curves from `ξ_n`, at a distance along the curve that goes to infinity. By (c) lines of arbitrarily high level meet this bounded set, and almost surely this is not the case.

Each `b_e(0)` occurs. Infinitely many points of the process have distance less than 1 from `b_e(0)` and lie in the sector on its left. Let `ξ` be such a point, far away. The curve from `ξ` in the proof of 2.2 moves towards `b_e(0)` at an angle of at least `φ - 2ε`, so it hits `b_e(0)` within a bounded distance. The curve on the other side of the sector is further away. So the route from 0 to `ξ` follows `b_e(0)` up to a point near `ξ`. QED

The set `E_1` of such a network has only one unbounded component. For the routes from 0 along the `N` curves `b_e(0)` have only 0 in common, so they belong to `N ≥ 3` different germs at 0. If there were two components, a point would have at most two germs, by 4.3 of `road-networks-have-one-or-two-infinite-road-systems-proof`.
