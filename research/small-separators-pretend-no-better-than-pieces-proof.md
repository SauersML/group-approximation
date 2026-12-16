---
rg: 2
id: small-separators-pretend-no-better-than-pieces-proof
kind: route
title: "Planar graphs: count edges with Euler's formula while the deceived places grow; in general: keep only the places that are deceived very far, cut what is left into parts that are smaller than this distance, and see that each part is a piece of the infinite network"
target: small-separators-pretend-no-better-than-pieces
requires: [discovery-rate-by-weights-and-by-pieces]
---

Notation as in the claim. `X[U]` is the network with the places `U` and all edges of `X` between them. `|X|` is the number of places.

## 1. Planar networks

Let `X` be a finite planar graph, `A = A_r(X)` for the tree with `d >= 3` neighbours at each place, not empty, and `U_j` the set of the places at distance at most `j` from `A`.

**Neighbours.** Let `j <= r - 1`. Each `y` in `U_j` has distance at most `r - 1` from some `x` in `A`, and the ball of radius `r` around `x` looks like the one in the tree. So `y` has exactly `d` neighbours in `X`. They lie in `U_(j+1)`.

**Cycles.** Let `j <= r - 1`. *Each cycle in `X[U_j]` has at least `2(r-j) + 2` edges.* For let a cycle with at most `2(r-j) + 1` edges go through a place `y` of `U_j`. All its places have distance at most `r - j` from `y`, so distance at most `r` from some `x` in `A`. So the ball of radius `r` around `x` contains a cycle and is not a ball of the tree.

**Edges.** By Euler's formula a planar graph with `V` places in which each cycle has at least `g >= 3` edges has at most `(g/(g-2)) V` edges; this holds also if there is no cycle, and for graphs that are not connected (add over the components). With `g = 2(r-j) + 2` the number `E(U_j)` of edges in `X[U_j]` is at most `(1 + 1/(r-j)) |U_j|`, for `j <= r - 1`.

**Growth.** Let `1 <= j <= r - 1`. The edges with at least one end in `U_(j-1)` are `d |U_(j-1)| - E(U_(j-1))` in number, and all of them are in `X[U_j]`. So with `i = r - j`

    (d - 1 - 1/(i+1)) |U_(j-1)|  <=  (1 + 1/i) |U_j|,

    |U_j| / |U_(j-1)|  >=  (d-1) (1 - 1/((d-1)(i+1))) (1 - 1/(i+1)).

Here `i` runs from `r - 1` down to 1. The product of `1 - 1/k` over `k = 2, ..., r` is `1/r`. As `1 - q/k >= (1 - 1/k)^q` for `0 < q <= 1`, the product of `1 - 1/((d-1)k)` is at least `r^(-1/(d-1))`. So

    |X|  >=  |U_(r-1)|  >=  (d-1)^(r-1) r^(-1 - 1/(d-1)) |A|.

**Trees.** Let `Q` be a finite set of places in the infinite tree, not empty. It has at most `|Q| - 1` edges inside. So at least `d|Q| - (|Q| - 1)` edges have an end in `Q`. They form a graph without cycles on places at distance at most 1 from `Q`; so there are at least `(d-1)|Q| + 2` such places. We repeat this `r` times and get `|P| >= (d-1)^r |int_r P|` for each finite `P`, and not equality. For balls `P` of radius `R` the quotient `|int_r P|/|P|` tends to `(d-1)^(-r)` for `R -> infinity`. So for the tree the supremum is `a_P(r) = (d-1)^(-r)`, and `delta_P = log(d-1)`. The pieces are finite trees, so planar. QED

## 2. Two remarks on balls

(i) *If `x` is in `A_(r+t)(X)`, then each place `y` at distance at most `t` from `x` is in `A_r(X)`.* For the ball of radius `r` around `y` lies in the ball of radius `r + t` around `x`, with the shortest ways from `y`. The same holds in `Y`, and all places of `Y` look alike.

(ii) *Let `U = A_r(X)`. If `x` is in `A_(r+t)(X)`, then `x` is deceived up to `t` in `X[U]`.* For by (i) the ball of radius `t` around `x` lies in `U`.

If `W` is hereditary, then (ii) gives `|A_(r+t)(X)| <= a_W(t) |A_r(X)| <= a_W(t) a_W(r) |X|`. So `a_W(r+t) <= a_W(r) a_W(t)`, the limit `delta_W` exists, and `a_W(r) >= e^(-delta_W r)` for all `r` (Fekete).

*Pieces.* Let `P` be a finite set of places of `Y`. If the ball of radius `r` around `x` in `Y[P]` looks like `B_r`, then all places at distance less than `r` from `x` in `Y[P]` have all their `d` neighbours in `P`. So the whole ball of `Y` around `x` lies in `P`. So `A_r(Y[P]) = int_r P`.

*Two cases.* If `a_W(r) = 0` for some `r`, then `delta_W` is infinite. Otherwise, for each `r`, `W` contains a network in which some place is deceived up to `r`; as `W` is hereditary, it contains `B_r`, and each finite piece `Y[P]`, since `P` lies in a ball. So `a_W >= a_P` and `delta_W <= delta_P`.

*When is `delta_P = 0`?* If `|int_1 P| <= q |P|` with some `q < 1` for all `P`, then `a_P(r) <= q^r`, since `int_(r+1) P` lies in `int_1 (int_r P)`. Otherwise there are `P` for which `|P \ int_1 P|/|P|` is as small as we like. If `x` is in `P` but not in `int_r P`, then a place of `P \ int_1 P` has distance less than `r` from `x`. So `|P \ int_r P| <= |B_r| |P \ int_1 P|`, and `a_P(r) = 1` for all `r`.

## 3. Families that can be cut into small parts

Let `W` be hereditary and let it have the second property. If `delta_W` is infinite, there is nothing to show. Otherwise write `D = delta_W`. Fix `r >= 1` and `y > 0`. We show `a_P(r) >= e^(-(D+y) r)`.

Let `eps > 0`, let `k` belong to `eps`, and let `m` be a whole number with `m r >= k + r`.

**A good scale.** Let `N > m` be large. As `a_W(N r) >= e^(-D N r)`, there is an `X` in `W` with `|A_(Nr)(X)| >= (1/2) e^(-D N r) |X|`. Let `n_j = |A_(jr)(X)|`. The product of `n_(j+1)/n_j` over `j = m, ..., N-1` is `n_N/n_m >= (1/2) e^(-D N r)`. So there is a `j >= m` with `n_(j+1)/n_j >= ((1/2) e^(-D N r))^(1/(N-m))`. For `N -> infinity` the right side tends to `e^(-D r)`. So we can take `N` such that it is at least `e^(-(D+y) r)`.

**Restriction.** Let `X' = X[A_(jr)(X)]`. It is in `W`. All its places are deceived up to `m r` in `X`. So they have at most `d` neighbours in `X'`. And at least the share `e^(-(D+y) r)` of its places, namely those in `A_((j+1)r)(X)`, have their whole ball of radius `r` of `X` in `X'`, by (i).

**Cutting.** Remove at most `eps |X'|` edges from `X'` such that only parts with at most `k` places are left. Let `C` be such a part (connected) and `x` in `C`. Each place of `C` has distance less than `k` from `x`. As `x` is deceived up to `m r >= k + r`, there is an isomorphism `f` from the ball of radius `k + r` around `x` in `X` to the one around a place of `Y`. Let `P_C = f(C)`. This is a finite set in `Y` with `|C|` places. Let `z` be a place of `C` whose ball of radius `r` in `X` lies in `X'` and has no place at which an edge was removed. Then this ball is connected in what is left, so it lies in `C`, and its image is the ball of radius `r` around `f(z)` in `Y`. So `f(z)` is in `int_r P_C`.

**Counting.** Each place of `X'` has at most `|B_r|` places of `X` at distance at most `r`, as it is deceived up to `m r >= r`. So at most `2 eps |X'| |B_r|` places `z` have a place in their ball of radius `r` at which an edge was removed. So

    sum over C of |int_r P_C|  >=  (e^(-(D+y) r) - 2 eps |B_r|) |X'|  =  (e^(-(D+y) r) - 2 eps |B_r|) (sum over C of |P_C|).

So one of the `P_C` has `|int_r P_C| >= (e^(-(D+y) r) - 2 eps |B_r|) |P_C|`. For `eps -> 0` and then `y -> 0` we get `a_P(r) >= e^(-D r)`. This holds for all `r`, so `delta_P <= D`. QED

**Values and examples.** The value for the tree is in Section 1; the other ones are in `discovery-rate-by-weights-and-by-pieces` (Theorem 2; `int_r P` depends only on the graph and not on the names of the edges). Planar graphs with at most `d` neighbours at each place can be cut into small parts by the separator theorem of Lipton and Tarjan, used again and again; for graphs on a fixed surface, of bounded tree width, or without a fixed minor this follows from the theorem of Alon, Seymour and Thomas. Free groups with free generators, and surface groups with their usual generators, have planar Cayley graphs, so all their pieces are planar.

**The corollary.** Suppose the contrary. Let `W` be the family of all `X_i[U]`. It is hereditary, and by the assumption it can be cut into small parts. So `delta_W >= delta_P > c`. But `a_W(r_i) >= e^(-c r_i)` and `r_i -> infinity`, so `delta_W <= c`, a contradiction. QED

## 4. Every value between occurs

Let `Y` be the tree with `d >= 3` neighbours at each place, `0 <= c <= log(d-1)`, and `q` in `[1/2, 1]` the number with `c = (2q - 1) log(d-1)`.

**Networks in layers.** Choose for each `i = 0, 1, 2, ...` a pair `(a_i, b_i)`, either `(1, d-1)` or `(d-1, 1)`, such that among each `r` pairs in a row the number of those of the first kind differs from `q r` by at most 1. (For example: the pair `i` is of the first kind if `floor((i+1) q) > floor(i q)`.) For each `R` there is a finite network with layers `L_0, ..., L_R` in which each place of `L_i` has `b_i` neighbours (*children*) in `L_(i+1)`, if `i < R`, and `a_i` neighbours (*parents*) in `L_(i-1)`, if `i > 0`, and no others. We only need `|L_i| b_i = |L_(i+1)| a_(i+1)`, which is possible with whole numbers if `|L_0|` is a multiple of `(d-1)^R`; several connections between the same places are allowed at first. Since free groups are residually finite, each component has a finite covering without cycles of at most `2R + 1` edges (a double connection counts as a cycle with 2 edges). Let `X_R` be the union of these coverings. Its layers have the same properties, and the same proportions, since these follow from `|L_i| b_i = |L_(i+1)| a_(i+1)`. Let `W` be the family of all `X_R[U]`.

**Upper bound for the shares.** Let `U` be a set of places of `X = X_R`, and let `x` in `L_i` be deceived up to `r >= 1` in `X[U]`. Then each place at distance less than `r` from `x` in `X[U]` has `d` neighbours in `U`, so all its children and parents exist and are in `U`. So `i + r <= R`, and all ways of `r` steps down from `x`, from parent to child, stay in `U`. Let `x` send the amount `1/(a_(i+1) ... a_(i+r))` along each such way to its end. There are `b_i ... b_(i+r-1)` ways. So `x` sends in total

    b_i ... b_(i+r-1) / (a_(i+1) ... a_(i+r))  =  (a_i/a_(i+r)) (product of b_j/a_j for i <= j < i+r)  >=  (d-1)^(-3) e^(c r),

since `b_j/a_j` is `d-1` or `1/(d-1)`, and the first case occurs at least `q r - 1` times. A place `y` of `L_(i+r)` is the end of `a_(i+1) ... a_(i+r)` such ways, so it receives at most 1 from `L_i`, and nothing from other layers. So `(d-1)^(-3) e^(c r) |A_r(X[U])| <= |U|`. This holds for all `R` and `U`, so `delta_W >= c`.

**Lower bound.** In `X_R` with `R > 2r` each place in a layer `L_i` with `r <= i <= R - r` is deceived up to `r`: all places at distance less than `r` have `d` neighbours, and there are no short cycles. As above, `|L_i|/|L_0| = b_0 ... b_(i-1)/(a_1 ... a_i)` lies between `C^(-1) e^(c i)` and `C e^(c i)`, where `C = (d-1)^3`. The sum of `e^(c i)` over `r <= i <= R - r`, divided by the sum over `0 <= i <= R`, tends to `e^(-c r)` for `R -> infinity`, also for `c = 0`. So for large `R` the share of these layers is at least `e^(-c r)/(2 C^2)`. So `a_W(r) >= e^(-c r)/(2 C^2)` for all `r`, and `delta_W <= c`. QED
