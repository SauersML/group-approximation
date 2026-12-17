---
rg: 2
id: traffic-on-major-roads-can-be-infinite-proof
kind: route
title: "All points use the red tree, and crossings of a blue road become rarer at smaller scales; the mean length stays finite, but at each scale many short trips must go around the end of the road"
target: traffic-on-major-roads-can-be-infinite
requires: [one-route-to-infinity-does-not-force-merging]
---

We use the pair of disjoint trees `T_1` (red), `T_2` (blue) and the notation from section 1 of `one-route-to-infinity-does-not-force-merging-proof` (1.1, 1.2, 1.3 (a), (b), 1.6): triangulations `𝒯_n`, `g_n = 2^(n/2)`, level `λ`, street `X(b)` and its parent `P(b)`, climbing paths, pockets. (The pair of trees is due to Le, Milenković, Solomon, Zhang.) Blue vertices have odd level, and for odd `n` the triangles of `𝒯_n` have blue legs and a red hypotenuse. Points `z,w` lie on no edge.

For odd `n` let `𝒮_n` be the set of the squares with blue sides of length `g_n` that consist of two triangles of `𝒯_n` with a common hypotenuse. They are nested, and each square of `𝒮_(n+2)` consists of four squares of `𝒮_n`. The interiors of the squares of `𝒮_n` are the components of the complement of the union of all blue streets of level `≥ n`, taken together with their ends. A pocket of a blue vertex of level `k` is a square of `𝒮_(k-2)`, so its side is `g_k/2`.

## 1. The network

For a blue vertex `b` let `i(b) = (level P(b) - λ(b))/2`, an integer `≥ 1`. Let `q_i = min(1, 3/i)`. Independently of each other the blue vertices are *open*, `b` with probability `q_(i(b))`.

Let `ℬ_o(z,w)` be the set of the open blue vertices `b` for which `z` and `w` lie in two different pockets of `b`. **Rule.** If `ℬ_o(z,w)` is empty, `R(z,w)` is the simple path in `T_1 ∪ {z,w}`. If not, let `b` be its element of the lowest level; `R(z,w)` goes from `z` in its pocket on red roads to `b`, and from `b` in the other pocket to `w`. This is the rule for two red points in section 2 of the page above, with open vertices only.

*The routes are compatible.* The proof is 3.1 of that page. It uses only that `ℬ(z,w)` consists of all vertices of a fixed set for which `z` and `w` lie in two different pockets, and that one crosses at the lowest one. The fixed set can be that of the open vertices.

Rotate and scale at random as usual. The law of a mark depends only on a difference of levels, so the law is invariant under translations, rotations and scalings. (Distance 1 after the scaling corresponds to a distance between 1/2 and 1 before; section 2 only uses that it is at most 1.) `p(1) < ∞`, because a point of `R(z,w)` on a street of level `s` has distance at most `3 g_s` from `z` or from `w`, and the streets with `3 g_s ≥ 1` have finite length per unit area. The routes are jointly measurable in the end points and the randomness.

## 2. The mean length is finite

Let `|z - w| = 1`, and let `G` be the highest level of a blue street that meets the segment `[z,w]`.

**2.1.** *`len R(z,w) ≤ C g_G`.* The points lie in one square `S` of `𝒮_(G+2)`. If `b ∈ ℬ_o(z,w)`, then the pocket of `b` that contains `z` does not contain `w`, so it is smaller than `S` and `λ(b) ≤ G + 2`. A route that crosses at `b` has length at most `6 g_(λ(b))`, by 1.3 (a). If `ℬ_o(z,w)` is empty, both points climb inside their triangles of `𝒯_(G+2)` to the common red hypotenuse in `S`, and the length is again at most `C g_G`.

**2.2.** Let `Y` be a blue street of level `G ≥ 1` that meets `[z,w]` in a point `x`. The mean number of such `Y` is at most `C/g_G`. Let `u ∈ (0,g_G)` be the distance of `x` from the end of `Y` on its side. Given that there is such a street, `u` is uniform and independent of the marks. (More exactly: the mean number of such `Y` with `u ∈ A` is at most `C|A|/g_G^2`. If a condition on the marks has probability at most `π(u)` for each `u`, then the mean number of such `Y` that satisfy it is at most `(C/g_G^2) ∫ π(u) du`.) Let `i ≥ 1` and `g = 2^(-i) g_G`. The vertices of level `G - 2i` on this half of `Y` are the odd multiples of `g`; for such a `b` we have `P(b) = Y` and `i(b) = i`. The point `u` has distance less than `g/2` from one of them if and only if the binary digits of `u/g_G` with the numbers `i` and `i+1` are different. (Both cases, 01 and 10, mean this.) For different `i` these events are independent and have probability 1/2, because the digits are independent and fair.

*If this happens for `i`, if `b` is open, and if `u` has distance at least 4 from all multiples of `g/2`, where `g ≥ 16`, then `z` and `w` lie in two pockets of `b`, and `len R(z,w) ≤ 6g`.* For the two pockets of `b` at the side `[b, b ± g/2]` are squares with this side, one on each side of `Y`, and `z`, `w` have distance at most 1 from `x`.

**2.3.** Let `h = log_2 g_G`, `h ≥ 16`, and `0 ≤ j ≤ h/2`. (For the finitely many smaller `G ≥ 1` we use 2.1.) For `i ≤ (h+j)/2` we have `2^(-i) g_G ≥ 2^(h/4) ≥ 16`. If `len R(z,w) > 6 · 2^(-j) g_G`, then for each `i` with `j < i ≤ (h+j)/2` the event in 2.2 fails. So either `u` is closer than 4 to a multiple of `2^(-(h+j)/2-1) g_G`, which has probability at most `C 2^(-(h-j)/2) ≤ C 2^(-h/4)`; or for all these `i` the digits agree or `b` is not open, which has probability

`Π (1 - q_i/2) ≤ C ((j+1)/(h+1))^(3/2)`,

since `q_i/2 = 3/(2i)` for `i ≥ 3`. For `j > h/2` we use the bound 1. So the part of the mean of `len R(z,w)` that belongs to `G` is at most

`(C/g_G) · g_G · ( Σ_(j ≤ h/2) 2^(-j) [ ((j+1)/(h+1))^(3/2) + 2^(-h/4) ] + Σ_(j > h/2) 2^(-j) ) ≤ C' (h+1)^(-3/2)`.

Here `h = G/2`, and the sum over all odd `G ≥ 1` is finite. If no street of level `≥ 1` meets `[z,w]`, the length is bounded by 2.1. So `E D_1 < ∞`, and the network is a SIRSN. QED

## 3. Free cells

Let `Y` be a blue street of level `G`, `c` its centre, `e` one of its ends, and `Y_e` the half `[e,c]`. For `i ≥ 0` we divide `Y_e` into `2^i` *cells of order `i`*, segments of length `2^(-i) g_G`. One of the two ends of a cell `J` of order `i` is a vertex of level exactly `G - 2i`: for `i ≥ 1` an odd multiple of `2^(-i) g_G`, for `i = 0` the centre `c`. We call it `b_J`. The other end has a higher level.

`Y_e` itself is *free*. If a cell `J` of order `i` is free, then its half that does not contain `b_J` is free, and its half that contains `b_J` is free if and only if `b_J` is not open. Halves of cells that are not free are not free.

**3.1.** *Let `J` be a free cell of order `i`, `g = 2^(-i) g_G`, and let `S_1`, `S_2` be the two squares of `𝒮_(G-2i)` with the side `J`. Let `z ∈ S_1` and `w ∈ S_2` have distance more than `g/2` from `Y`. Then `ℬ_o(z,w)` is empty.*

Let `z`, `w` lie in two different pockets of a blue vertex `b` of level `k`. We show that `b` is not open.

* If `k ≤ G - 2i`, the four pockets of `b` lie in a square with centre `b`, sides parallel to those of `S_1`, and side length `g_k ≤ g`. But `z` and `w` have distance more than `g` in the direction orthogonal to `Y`. So this is impossible.
* So `k ≥ G - 2i + 2`. The pockets of `b` are squares of `𝒮_(k-2)`, so that of `z` contains `S_1` and that of `w` contains `S_2`. So both closed pockets contain `J`. Two pockets of `b` have only `b` in common, or a side with the end `b` and length `g_k/2`. So `J` lies in such a side. This side is blue and contains `J`, so it lies on `Y`. So `b` is a vertex on `Y`, of level `k = G - 2i'` with `0 ≤ i' < i`, and `J` lies within distance `g_k/2` of `b`. So `b = b_(J')` for the cell `J'` of order `i'` that contains `J`, and `J` lies in the half of `J'` that contains `b`. As `J` is free, this half is free, so `b` is not open.

**3.2.** *Let `J` be a free cell and let `Z_i` be the number of free cells of order `i` in `J`. Almost surely `Z_i ≥ (2-δ)^i` for each `δ > 0` and all large `i`.* `Z_i` does not decrease, and it depends only on marks of vertices of level above `G - 2i`. For `i ≥ 1` the vertices `b_(J')`, `J'` of order `i`, are open with probability `q_i`, independently of these marks. If `q_i ≤ 1/2`, then `Z_(i+1) > Z_i` with conditional probability at least 1/2. So `Z_i → ∞`. Let `Z_i = m`. Each vertex is `b_(J')` for at most two cells. So `Z_(i+1) - m` is a sum of independent variables with values in `{0,1}` or `{0,2}`, with mean `(1-q_i) m`, and by Hoeffding's inequality it is smaller than `(1 - q_i - δ) m` with probability at most `exp(-δ^2 m)`. With `δ = 1/4` and `q_i ≤ 1/4`: if `m` is large, then with probability near 1 all later steps have a factor at least `3/2`. As `Z_i → ∞`, almost surely `Z_i` grows at least like `(3/2)^i` from some `i` on. Then the exceptional probabilities are summable for each `δ > 0`, and `q_i → 0`. This gives the claim, with a slightly smaller `δ`.

## 4. The traffic is infinite

For `β > 2` the traffic on a set `A` is `ψ(A) = ∫∫ |z-w|^(-β) len(R(z,w) ∩ A) dz dw`. `E_1` is the set of the points on routes between points of a dense Poisson sample that have distance more than 1 from both ends.

**4.1.** *Let `Y, e, c` be as in section 3, and let `J` be a free cell of `Y_e` with distance `D > 0` from `e`. Let `f` be the red hypotenuse with the end `e` of a triangle of `𝒯_G` with the leg `Y_e`, and let `I` be the piece of `f` of length `D/4` at `e`. Then `I ⊂ R(z,w)` for all `z, w` as in 3.1, for each free cell in `J`. All these `z`, `w` have distance at least `3D/4` from `I`.*

Let `Δ, Δ'` be the two triangles of `𝒯_G` with the leg `Y_e`. Their right corner is `c`, and their hypotenuses `f`, `f'` are red and meet in `e`. A free cell in `J` is not adjacent to `e`, so its distance from `e` is at least its length, and `S_1`, `S_2` lie in `Δ` and `Δ'`, or the other way round. Let `z ∈ Δ`. By 3.1 `R(z,w)` is the simple path in `T_1 ∪ {z,w}`. By 1.3 (b) `z` climbs inside of `Δ` to a point `v` inside `f`, and `w` inside of `Δ'` to a point `v'` inside `f'`. So `R(z,w)` goes from `z` to `v`, along `f` to `e`, along `f'` to `v'`, and to `w`. Let `k` be the level of `v`. By 1.3 (a) `|z - v| ≤ 3 g_k`. As `v` and `e` are different vertices of `𝒯_k`, `|v - e| ≥ g_k`. So `D ≤ |z - e| ≤ 4 |v - e|`, and `I ⊂ [e,v]`. The last statement follows from `|z-e|, |w-e| ≥ D`.

**4.2.** *In the situation of 4.1, almost surely `ψ(I) = ∞` for all `β > 3`.* Let `J'` be a free cell of order `i` in `J`, and `g = 2^(-i) g_G`. The pairs `z ∈ S_1`, `w ∈ S_2` with distances more than `g/2` from `Y` form a set of measure `(g^2/2)^2`, and `|z-w| ≤ 3g`. For different cells, also of different orders, these sets are disjoint, because the distance of `z` from `Y` is between `g/2` and `g`. So

`ψ(I) ≥ (D/4) Σ_i Z_i (g^4/4) (3g)^(-β) = const · Σ_i Z_i 2^(-(4-β) i)`,

with a positive constant. By 3.2 `Z_i ≥ (2-δ)^i` for large `i`. If `β > 3`, then `2^(4-β) < 2`, and for small `δ` the sum is infinite.

**4.3.** *Almost surely there is a bounded set `B` with `ψ(E_1 ∩ B) = ∞` for all `β > 3`.* By 3.2 the half `Y_e` almost surely contains free cells that are not adjacent to `e`. Let `D(Y_e) > 0` be the supremum of the distances of free cells from `e`. Given the triangulations and the information whether `c` is open, the law of `D(Y_e)/g_G` is one of two laws on `(0,∞)`, and neither depends on `G`. So there is a `G` for which `D(Y_e) > 2` has conditional probability at least 1/2 in both cases. For the infinitely many streets of level `G` the marks are independent, so almost surely there is one with `D(Y_e) > 2`, and so with a free cell `J` at distance `D > 2` from `e`. (The marks used for `Y_e` belong to `c` and to vertices `b` with `P(b) = Y`, so different streets of one level use different marks.) For it, the points of `I` have distance at least `3/2` from `z` and `w` for all pairs in 4.2. The dense Poisson sample has a point `z` and a point `w` in the two open sets of 4.2 for one free cell in `J`. The route between them contains `I`, by 4.1. So `I ⊂ E_1`, and `ψ(E_1 ∩ B) ≥ ψ(I) = ∞` for each `B ⊃ I`. The final scaling by a factor between 1 and 2 only makes the distances larger. QED
