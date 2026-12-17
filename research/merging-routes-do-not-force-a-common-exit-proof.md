---
rg: 2
id: merging-routes-do-not-force-a-common-exit-proof
kind: route
title: "All points use the red tree; rare small squares get an antenna along the blue tree, and two points whose antennas meet may use the blue way; near each point there are squares with arbitrarily long antennas"
target: merging-routes-do-not-force-a-common-exit
requires: []
---

We use the pair of disjoint trees `T_1` (red) and `T_2` (blue) and the notation from section 1 of `one-route-to-infinity-does-not-force-merging-proof`: triangulations `𝒯_n`, `g_n = 2^(n/2)`, level `λ`, square `Q(b)`, street `X(b)`, parent, chains `C_i(z)`, climbing paths `ρ^i_z`, pockets. We need only its parts 1.1, 1.2, 1.3 (a), (b) and 1.6. (The pair of trees is due to Le, Milenković, Solomon, Zhang.) Blue vertices have odd level. For odd `n` the triangles of `𝒯_n` have blue legs, a blue right corner and a red hypotenuse. Points `z, w` lie on no edge.

For a blue vertex `b` let `P(b)` be the parent of `X(b)`. From `b` the climbing path `ρ^2_b` runs on `P(b)` to its centre, and so on. If two climbing paths have a point in common, they agree from there on. For points of a climbing path we write `p ≤ q` if `q` does not come before `p`. For `p ∈ T_2` let `L(p)` be the level of the street on which `ρ^2_p` leaves `p`. `L` does not decrease along a climbing path, and `L(b) = level P(b) ≥ λ(b) + 2`.

## 1. Squares and good pockets

**1.1 Squares.** Let `n` be odd. Each triangle of `𝒯_n` forms with its mirror image in the red hypotenuse a square with blue sides of length `g_n`. Let `𝒮_n` be the set of these squares. They are nested: in a square of `𝒮_(n+2)` with centre `o` one gets the triangles of `𝒯_n` by drawing the red heights from the two right corners to `o` and then the blue heights from `o` to the midpoints of the four sides; the latter divide it into four squares of `𝒮_n`.

For two points let `N(z,w)` be the smallest odd `n` such that one square of `𝒮_n` contains both. *If `A, A'` are disjoint squares (of any two sizes), then `N(z,w)` is the same for all `z ∈ A`, `w ∈ A'`.*

**1.2 Good pockets.** Let `b` be a blue vertex of level `k`. It is not the centre of `P(b)`. Of the two half-diagonals of `Q(b)` that lie on `P(b)`, let `h(b)` be the one that points away from the centre of `P(b)`. Two of the four pockets of `b` have one half of `h(b)` as a side, one on each side of `h(b)`. These are the *good pockets* of `b`. A pocket is a square of `𝒮_(k-2)`; one of its corners is `b`, the opposite corner `n` is red, and the red diagonal `[b,n]` is a half of `X(n)`.

(a) *Red roads in a pocket `A` of `b` can leave it only through `n`, and there they run on `X(n)`* (1.6 there). *So a simple path in `T_1` with no end in `A` does not meet `A`. From `z ∈ A` the path `ρ^1_z` climbs inside of `A` to a point of the diagonal; from there one can go on the diagonal to `b`.*

(b) *Let `A` be a good pocket of `b`, and let `x` be a point of `A` or a blue point of `∂A`. Then `ρ^2_x` passes `b`, and it stays in the closed square up to `b`.* Let `c, c'` be the other two corners, `c` on `X(b)` and `c'` on `h(b)`. They are midpoints of half-diagonals of `Q(b)`, so they have level `k-2`. The sides `[c,n]` and `[c',n]` lie on `X(c)` and `X(c')`. A path that starts in `A` climbs to a side of `A`, by 1.3 (b), for the triangles of `𝒯_(k-2)` in `A`. On `[c,n]` it goes to the centre `c`, then on the parent of `X(c)`, which is `X(b)`, to its centre `b`. On `[c',n]` it goes to `c'`, then on `P(b)` in the direction of the centre of `P(b)`, and this leads along `h(b)` to `b`. On the two sides at `b` it is the same.

For a point `z` let `V(z)` be the set of the blue vertices `b` with a good pocket that contains `z`; this pocket is called `A_z(b)`.

(c) *`V(z) ⊂ ρ^2_z`. If `b ≠ b'` are in `V(z)` and `b` comes before `b'` on `ρ^2_z`, then `A_z(b) ⊂ A_z(b')`, and `λ(b) < λ(b')`.* The first part is (b). Both pockets contain `z`, so one contains the other. They have different sizes, because pockets of different vertices of the same level are disjoint (1.6 there). If `A_z(b) ⊂ A_z(b')`, then `b` lies in the closed square `A_z(b')`, and `ρ^2_b` passes `b'` by (b), so `b` comes first.

(d) *Each square `S ∈ 𝒮_m` contains 8 good pockets of level `m-4`, squares of `𝒮_(m-6)`, and which squares these are depends only on the structure inside of `S`.* Let `o` be the centre of `S` and `c` the midpoint of a side. The segment `[c,o]` is a half of the street `X(c)`, by 1.1, and `λ(c) = m-2`. Its midpoint `b` has level `m-4`, and `P(b) = X(c)`. So `h(b)` is the half `[b,o]` of this segment, and the two good pockets of `b` lie in `S`. There are four choices of `c`.

## 2. Antennas

Fix `β` with `1/2 < β < 1`. Each good pocket `A` gets a mark `J(A) ∈ {0,1,2,...}` with `P(J(A) ≥ m) = β^m`. All marks are independent, also of the triangulations. Let `A` be a good pocket of `b`. Consider the points `c_0 = b`, `c_1` = centre of `P(b)`, `c_2` = centre of `P(c_1)`, and so on, on `ρ^2_b`. Let `t(A)` be the last of them with level at most `λ(b) + J(A)`. The *antenna* of `A` is the piece `[b, t(A)]` of `ρ^2_b`. It may be the single point `b`.

For `b ∈ V(z)` write `t_z(b) = t(A_z(b))`. Let `U(z) ⊂ ρ^2_z` be the union of the antennas `[b, t_z(b)]`, `b ∈ V(z)`.

**2.1.** *Let `z` be fixed. Almost surely: for each `k` the levels of `t_z(b)`, over all `b ∈ V(z)` with `λ(b) ≤ k`, are bounded; and each point of `ρ^2_z` lies in only finitely many antennas `[b, t_z(b)]`.* The set `V(z)` contains at most one vertex of each level and does not depend on the marks. So the probability that some `b ∈ V(z)` with `λ(b) ≤ k` has `λ(t_z(b)) ≥ H` is at most `β^(H-k)/(1-β)`. This tends to 0 for `H → ∞` with fixed `k`, and for `k → -∞` with fixed `H`. The first gives the first part. For the second part let `p ∈ ρ^2_z`, and let `c` be the centre of a street of `C_2(z)` that comes before `p`. If `b` comes before `c` and `p ∈ [b, t_z(b)]`, then `t_z(b)` is a centre that does not come before `c`, so its level is at least `H = λ(c)`. This holds only for finitely many `b`.

**2.2 The exit.** For `p ∈ U(z)` let `e(z,p)` be the vertex `b ∈ V(z)` with `p ∈ [b, t_z(b)]` for which `t_z(b)` is the last on `ρ^2_z`; if there are several with the same end, take the first of them. Let `π_z(p)` be the path that goes from `z` through the pocket `A_z(b)` to `b = e(z,p)` on red roads, as in (a), and then along the antenna to `p`.

(d') *Let `b = e(z,p)`, and let `b' ∈ V(z)` with `b ≤ b' ≤ p`. Then `t_z(b') ≤ t_z(b)`.* If `p ≤ t_z(b')`, this is the choice of `b`. If not, then `t_z(b') < p ≤ t_z(b)`.

## 3. The routes

The set `ρ^2_z ∩ ρ^2_w` is a climbing path. If `U(z) ∩ U(w)` is not empty, it has a first point on this path, since `U(z)` and `U(w)` are unions of closed pieces of which only finitely many meet a given bounded part of it (2.1, and the vertices of `V(z)` can accumulate only at `z`). We call it `p(z,w)`.

**Rule.** *If `p = p(z,w)` exists and `L(p) < N(z,w)`, then `R(z,w) = π_z(p) ∪ π_w(p)`. We call this a blue route. In all other cases `R(z,w)` is the simple path in `T_1 ∪ {z,w}`, a red route.*

**3.1.** *Let `R(z,w)` be blue, `b = e(z,p)` and `d = e(w,p)`. Then the pockets `A_z(b)` and `A_w(d)` are disjoint, and `[b,p] ∩ [d,p] = {p}`. So `R(z,w)` is a simple path. It consists of a red piece `Z` in `A_z(b)`, the path `[b,p] ∪ [d,p]` in `T_2`, and a red piece `W` in `A_w(d)`.* If the pockets meet, one contains the other, so one of them contains `z` and `w`. Say it belongs to `a ∈ {b,d}`. It is a square of `𝒮_(λ(a)-2)`. So `N(z,w) ≤ λ(a) - 2 < L(a) ≤ L(p)`, against the rule. Points of `[b,p]` are in `U(z)` and points of `[d,p]` are in `U(w)`. So a common point before `p` contradicts the choice of `p`.

Here `Z` and `W` are taken without the blue vertices `b`, `d`.

## 4. The routes are compatible

Let `R = R(z,w)` and `R' = R(z',w')`. We show that `R ∩ R'` is connected. For two red routes this is clear, since both are paths in one tree.

**4.1 Blue and red.** Let `R` be blue, with `b, d, p, Z, W` as in 3.1, and `R'` red. Then `R ∩ R' = (Z ∩ R') ∪ (W ∩ R')`, and both parts are connected. Suppose that both are not empty. Then `R'` meets the disjoint pockets `A_z(b)` and `A_w(d)`. By (a) it has an end in each, say `z' ∈ A_z(b)` and `w' ∈ A_w(d)`. So `b ∈ V(z')` with the same pocket and the same antenna, and so `p ∈ [b, t] ⊂ U(z')`, and in the same way `p ∈ U(w')`. So `p' = p(z',w')` exists and `p' ≤ p`. By 1.1 `N(z',w') = N(z,w)`. So `L(p') ≤ L(p) < N(z,w) = N(z',w')`, and `R'` is blue, a contradiction.

**4.2 Blue and blue.** Let `R'` have the data `b', d', p', Z', W'`. The blue pieces `[b,p] ∪ [d,p]` and `[b',p'] ∪ [d',p']` are paths in the tree `T_2`, so they meet in a connected set `D`. The red pieces `Z ∩ Z'`, `Z ∩ W'`, `W ∩ Z'`, `W ∩ W'` are connected as well.

(e) *If `Z ∩ Z'` is not empty, then `z, z' ∈ A_z(b) ∩ A_(z')(b')`. So `b, b' ∈ V(z) ∩ V(z')`, with the same pockets and the same antennas for `z` and `z'`.* Let `A = A_z(b)` and `A' = A_(z')(b')`, with the red corners `n` and `n'`. They meet, so one contains the other. If they are equal, then `b = b'`, since pockets of different vertices of the same level are disjoint, and there is nothing to show. By symmetry let `A` be smaller than `A'`. Then `z ∈ A ⊂ A'`. The street `X(n')` does not meet `A`: its centre `n'` is a corner of `A'` and not in `A`, so by (a) it could enter `A` only as the street `X(n)`; but `n` and `n'` have different levels. The path `Z'` arrives at `b'` on `X(n')`. Suppose that `z'` is not in `A`. Then `Z'`, cut off shortly before `b'`, is a simple path in `T_1` with no end in `A`, and by (a) it does not meet `A`. The rest of `Z'` lies on `X(n')` and does not meet `A` either. But `Z ∩ Z'` is a non-empty subset of `A`, a contradiction. So `z' ∈ A`.

So `Z ∩ Z'` and `Z ∩ W'` are not both non-empty: `z` would lie in the disjoint pockets of `b'` and `d'`. The same holds for each two of the four sets that share a letter. If necessary we exchange the names of `z'` and `w'`. So we may assume that `Z ∩ W'` and `W ∩ Z'` are empty.

(f) *If `Z ∩ Z'` and `D` are not empty, then `b = b'`.* Suppose not. By (c) and symmetry let `b` come before `b'` on `ρ^2_z`; then the same holds on `ρ^2_(z')`, since `ρ^2_b` is a part of both.

First, `p` comes before `b'`. For if `b' ≤ p`, then `t(b') ≤ t(b)` by (d'). As `p' ∈ [b', t(b')]`, also `p' ∈ [b, t(b)]`. So for `z'` and `p'` the vertex `b` was allowed, with an end that is not before that of `b'`, and `b` comes first. So `e(z',p') ≠ b'`, a contradiction.

So `b ≤ p < b' ≤ p'` on `ρ^2_b`. Moreover `p ∈ [b,t(b)] ⊂ U(z')`. Let `q ∈ D`.

* `q ∈ [b,p] ∩ [b',p']` is impossible, by the order.
* `q ∈ [b,p] ∩ [d',p']`: then `q ∈ U(z') ∩ U(w')`, so `p' ≤ q ≤ p`, a contradiction.
* `q ∈ [d,p] ∩ [b',p']`: then `b' ≤ q ≤ p`, a contradiction.
* `q ∈ [d,p] ∩ [d',p']`: then `p` and `p'` both lie on `ρ^2_q`, and `p` comes first. So `p ∈ [q,p'] ⊂ [d',p'] ⊂ U(w')`. Also `p ∈ U(z')`. So `p' ≤ p`, a contradiction.

(g) *If `Z ∩ Z'` and `W ∩ W'` are not empty, then `p = p'`, `b = b'`, `d = d'`.* By (e) `p ∈ [b,t(b)] ⊂ U(z')` and `p ∈ U(w')`, so `p' ≤ p`. By symmetry `p ≤ p'`. So `p = p'`. Now `D` is not empty, and (f) gives `b = b'`, and in the same way `d = d'`.

*Conclusion.* If only one of the sets `Z ∩ Z'`, `W ∩ W'`, `D` is not empty, we are done. If `Z ∩ Z'` and `W ∩ W'` are both not empty, then `D` is not empty by (g). So if two of the sets are not empty, `D` is one of them. If `Z ∩ Z'` is one of them, then `b = b'` by (f), so both `Z` and `Z'` end at `b` along the same diagonal, and `b ∈ D`; so `(Z ∩ Z') ∪ D` is connected. The same holds for `W ∩ W'` and `d`. So `R ∩ R'` is connected. QED

## 5. Length

**5.1.** *There is a constant `C` such that*

(i) *`len R(z,w) ≤ C g_n` if one square of `𝒮_n` contains `z` and `w`;*

(ii) *`len R(z,w) ≤ C g_k` if `z` and `w` lie in the two good pockets of a blue vertex `b` of level `k`.*

*(i)* Let `R(z,w)` be blue. Then `L(p) < N(z,w) ≤ n`. The path from `z` to `b = e(z,p)` has length at most `2 g_(λ(b))`, and `λ(b) < L(p)`. The path from `b` to `p` is a part of `ρ^2_z` on streets of level at most `L(p) < n`, so its length is at most `2 g_n`, by 1.3 (a). The same holds for `w`. If `R(z,w)` is red: the only red edge of the triangle of `𝒯_n` that contains `z` is its hypotenuse `f`, and the same `f` belongs to the triangle of `w`. Both points climb inside their triangles to `f`, on ways of length at most `2 g_n`, and `f` has length `√2 g_n`.

*(ii)* Let `A ∋ z` and `A' ∋ w` be the two good pockets, and let `s = L(b)` be the level of `P(b)`. The vertex `b` is in `U(z)` and in `U(w)`. So `p = p(z,w)` exists and `p ≤ b`. The half of `P(b)` that contains `h(b)` is a leg of two triangles of `𝒯_s`, so it is a common side of two squares of `𝒮_s`. One of them contains `A` and the other one `A'`. So `N(z,w) > s = L(b) ≥ L(p)`, and the route is blue. Let `a = e(z,p)`. Then `a ≤ p ≤ b`, so `A_z(a) ⊂ A` by (c), and the way from `a` to `p` lies in the closed square `A` by (b). It runs on streets of level below `k-2`, on ways of total length at most `2 g_(k-2)`, and then on the boundary of `A`. So `π_z(p)` has length at most `C g_k`, and so has `π_w(p)`.

**5.2.** *Let `|z - w| = 1`. For odd `n ≥ 1`, `P(len R(z,w) > C g_n) ≤ C' g_n^(-9/8) (1 + log g_n)`. So the mean of `len R(z,w)` is finite.* We may assume that `n` is large. Let `t = g_n^(1/4)`. By invariance under translations the probability that `z` lies in a certain kind of place is the density of these places.

* If one square of `𝒮_n` contains `z` and `w`, use (i).
* If not, a side of such a square separates `z` and `w`, so it has distance at most 1 from `z`. The probability that in addition a vertex of `𝒯_n` has distance at most `20 t` from `z` is at most `C' t^2/g_n^2 = C' g_n^(-3/2)`.
* If there is no such vertex, only one edge `f` of `𝒯_n` comes nearer than `5t` to `z`. It is blue and separates `z` and `w`. It lies on one half of a blue street `Y`. Let `u ∈ [0,g_n]` be the coordinate on `f` that grows in the direction of the centre of `Y`, and let `u(z)` be the coordinate of the projection of `z`. For odd `k < n` the vertices of level `k` on `f` are the odd multiples of `g_k`. Let `b = (2i+1) g_k` be one of them. Then `P(b) = Y`, `h(b)` is the segment from `b` to `2i g_k`, and the good pockets of `b` are the two squares with the side `[b - g_k/2, b]`. So if `u(z)` is in this interval, with distance at least 4 from its ends, then `z` and `w` lie in the two good pockets of `b`, and by (ii) `len R(z,w) ≤ C g_k`.
* Take all odd `k` with `√t ≤ g_k ≤ t`, and let `r` be their number; then `2^r ≥ √t/2`. Write `u(z)` in binary, with the units `g_n/2, g_n/4, ...`. Then `u(z)` lies in one of the intervals for `k` if and only if the digit of `g_k` is 0 and the next one, that of `g_k/2`, is 1. If this fails for each of the `r` values of `k`, then in a block of `r+1` digits there is no 0 with a 1 right after it. So the block is `1...10...0`, and only `r+2` of the `2^(r+1)` blocks are of this kind. So the proportion of these `u` is at most `C' (1 + log t)/√t`. All ends of the intervals are multiples of `g_k/2 ≥ √t/2` for the smallest `k`, so the points with distance less than 4 from an end have proportion at most `C'/√t`.
* So the density of the bad points is at most `C' (1 + log t)/(g_n √t)`. QED

## 6. The network has the properties

Rotate the plane by a uniform angle and scale it by `2^U`, `U` uniform on `[0,1]`, both independent of the rest.

**6.1 It is a SIRSN.** The law of the triangulations is invariant under translations and under scaling by 2, which adds 2 to all levels. The rules only compare levels, and the law of a mark does not depend on the size of the pocket. So after the rotation and the scaling the law is invariant under translations, rotations and all scalings. Compatibility is section 4, and `E D_1 < ∞` is 5.2. (After the scaling, distance 1 corresponds to a distance between 1/2 and 1; the proof of 5.2 only uses that it is at most 1.) Each route is simple and has finite length, and its corners accumulate only at its two ends. `p(1) < ∞`: each route from `z` to `w` runs on streets of the chains `C_1` and `C_2` of `z` and of `w`. A point on a street of level `s` in a chain of `z` has distance at most `3 g_s` from `z`. So points of the route with distance at least 1 from both ends lie on streets of level `s` with `3 g_s ≥ 1`, and these have finite length per unit area.

The routes are measurable functions of the end points, the triangulations and the marks.

**6.2 The infinite routes merge: (49) holds.** Let `z` be fixed and `r > 0`. We show: *for all `w` outside of a random bounded set, `R(z,w)` agrees with `ρ^1_z` until this leaves `B(z,r)`.*

Let `k` be so large that `ρ^1_z` leaves `B(z,r)` before it enters a street of level `≥ k`. First let `R(z,w)` be blue with exit `b = e(z,p)`. If `λ(b) > k`, then `R(z,w)` follows `ρ^1_z` up to its entry on the street `X(n)` of level `λ(b) - 1 ≥ k`, and we are done. If `λ(b) ≤ k`, then by 2.1 the point `p` lies on a bounded piece `K` of `ρ^2_z` that does not depend on `w`. The point `p` lies on a street of `C_2(w)`. The levels of the streets that meet `K` have a finite maximum `s`. So `|w - p| ≤ 3 g_s`, and `w` lies in a bounded set. Now let `R(z,w)` be red. It leaves `ρ^1_z` on a street of `C_1(z)`. If this happens before `ρ^1_z` has left `B(z,r)`, the street has level `< k`, and `R(z,w)` descends from it to `w`. So `|z - w| ≤ 6 g_k`.

This is Aldous's property (48), and the infinite route from `z` is `ρ^1_z`. As `T_1` is a tree in which all climbing paths have a common tail, the infinite routes from 0 and from `(1,0)` merge almost surely.

**6.3 There is no common exit: (50) fails.** *Let `Ξ` be the union of increasing Poisson samples `Ξ(λ)`, `λ > 0`, independent of the network. For all `0 < ε < 1 < B`, the probability that all routes from points of `Ξ ∩ B(0,ε)` to points of `Ξ` outside of `B(0,B)` leave the unit disc for the first time in the same point is at most 1/2.* This probability is `1 - Q(∞,ε,B)`, because the event for `Ξ` is the decreasing limit of the events for `Ξ(λ)`. It does not decrease if `B` grows, since then there are fewer routes. So let `ε` be fixed; it is enough to show the bound `1/2 + o(1)` for `B → ∞`. Steps 1 to 4 use the network before the final rotation and scaling. This is allowed: if the angle and the factor `2^U` are fixed, the three discs only change their radii by one common factor between 1/2 and 1, and the argument is the same; then one takes the mean over `U`.

*Step 1.* Let `n` be odd and large. Let `Δ ∈ 𝒯_n` be the triangle that contains 0, and `c` its right corner. One leg of `Δ` lies on `X(c)` and the other one on `P(c)`. The structure inside of `Δ` is symmetric under the reflection of `Δ`. So with probability 1/2 the first blue street of level `≥ n` in `C_2(0)` is `Y = X(c)`. Suppose this, and let `y` be the entry. Let `w_0` be the mirror image of 0 in the line of `Y`. The inside of the mirror image `Δ*` of `Δ` is the mirror image of the inside of `Δ`. So `ρ^2_(w_0)` enters `Y` in the same point `y`, and `ρ^2_0 ∩ ρ^2_(w_0)` starts in `y`. We have `L(y) = n`. The points 0 and `w_0` lie in two squares of `𝒮_n` with a common side on `Y`. So `N(0,w_0) ≥ n+2 > L(y)`. The probability that the distance of 0 from `Y` is less than `B` tends to 0 as `n → ∞` with fixed `B`. So we may assume that it is larger than `B`; then `|w_0| > B`.

*Step 2.* Almost surely 0 lies in good pockets of arbitrarily small size: by (d) each square of `𝒮_m` contains 8 of the 64 squares of `𝒮_(m-6)` in it as good pockets, so the chance to miss them for `j` steps in a row is `(7/8)^j`. We use only these pockets, for squares `S` with `0 ∈ S ⊂ Δ`. The structure inside of `Δ*` is the mirror image of that inside of `Δ`, and by (d) it depends only on the structure inside of `S` that the pocket is good. So its mirror image is a good pocket as well. So we find `a ∈ V(0)` and its mirror image `a* ∈ V(w_0)` with these properties: the pocket `A_0(a)` lies in `Δ ∩ B(0,ε)`, its mirror image `A_(w_0)(a*)` lies outside of `B(0,B)`, and `a`, `a*` come before `y`. For all `z ∈ A_0(a)`, `w ∈ A_(w_0)(a*)` the paths `ρ^2_z`, `ρ^2_w` pass `a` and `a*`, by (b). So their common part starts in `y` as well, and `N(z,w) = N(0,w_0)` by 1.1.

*Step 3.* Let `A_0(a) ∈ 𝒮_m`. For each `i ≥ 0` it contains `4^i` squares of `𝒮_(m-2i)`, so by (d) at least `4^i` good pockets of level `m - 2i - 4`. For a given `H` the antenna of such a pocket contains all centres of level at most `H` on its path if its mark is at least `H - m + 2i + 4`. This has probability at least `β^(2i + H - m + 4)`. The marks are independent, and `4^i β^(2i) → ∞` for `i → ∞`. So almost surely there is such a pocket `A` in `A_0(a)`, smaller than `A_0(a)`, for each `H`. This holds also if `H` depends on the marks of the larger pockets. We choose `H ≥ n` and larger than the levels of all `t_0(b)` with `b ∈ V(0)`, `a ≤ b ≤ y`; these are finitely many. In the same way there is a pocket `A*` in `A_(w_0)(a*)` with such an antenna. The first centre that `ρ^2_0` reaches from `y` on is `c`, of level `n ≤ H`. So both antennas contain `y`.

Now let `z ∈ A` and `w ∈ A*`. Then `p(z,w) = y` and `L(y) < N(z,w)`. So `R(z,w)` is blue. Its exit `b = e(z,y)` is a vertex of `V(z)` whose antenna ends at least as late as that of `A`. It comes before `a`: a pocket that contains `z` and is not smaller than `A_0(a)` contains `A_0(a)`, so the vertices of `V(z)` from `a` on are also in `V(0)`, with the same antennas. For those up to `y` the antenna does not end later than that of `A`: its end is a centre of level below `H`, or the vertex itself, which is not after `y`. And the vertex of `A` comes before them. So by 2.2 none of them is the exit. So `A_z(b) ⊂ A_0(a) ⊂ B(0,ε)`. From `b` on the route is blue up to `y`, and `y ∈ Y` has distance more than `B` from 0. So `R(z,w)` leaves the unit disc for the first time in a blue point.

*Step 4.* Let `z_0` be a point of `Ξ ∩ B(0,ε)`, chosen by a rule that does not use the network. By 6.2 with `z = z_0`, `r = 2`, the probability that all routes from `z_0` to points outside of `B(0,B)` follow `ρ^1_(z_0)` until this leaves the unit disc tends to 1 as `B → ∞`. Then they leave it in a red point.

The sets `A` and `A*` are open, so they contain points of `Ξ`. As `T_1` and `T_2` are disjoint, the exits in Steps 3 and 4 are different. For `B → ∞` this happens with probability at least `1/2 - o(1)`. QED
