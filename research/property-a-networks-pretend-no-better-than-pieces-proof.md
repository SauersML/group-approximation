---
rg: 2
id: property-a-networks-pretend-no-better-than-pieces-proof
kind: route
title: "Property A gives, for every finite set of places, a cheap cut into parts of bounded diameter; so the family of all parts of the networks is hereditary and can be cut into small parts, and the theorem on such families applies"
target: property-a-networks-pretend-no-better-than-pieces
requires: [small-separators-pretend-no-better-than-pieces]
---

Notation as in the claim. `X[U]` is the network with the places `U` and all edges of `X` between them, `|U|` the number of places.

**What we use.** Let `Z` be a metric space of bounded geometry (for each `R` the balls of radius `R` have a bounded number of points). By Sako's theorem property A of `Z` is equivalent to the operator norm localization property, and this is equivalent to the *metric sparsification property*: for each `q < 1` and each `m` there is a number `f` such that for each finite measure `mu` on `Z` there is a set `O` in `Z` with `mu(O) >= q mu(Z)` that is a union of sets `O_1, O_2, ...`, each of diameter at most `f`, with distance at least `m` between any two of them.

**1. All parts can be cut.** Let `Z` be the coarse disjoint union of the `X_i`; on each `X_i` the distance is the one in the network, and different `X_i` have distance at least 2. As the degrees are at most `D`, `Z` has bounded geometry. Let `W` be the family of all networks `X_i[U]`. It is hereditary. Let `eps > 0`. We take the number `f` for `q = 1 - eps/D` and `m = 2`. Let `U` be a set of places of `X_i`, not empty, and `mu` the measure that counts the points of `U`. We get sets `O_j`. Now remove from `X_i[U]` all edges with an end outside the union `O` of the `O_j`. At most `(eps/D) |U|` places of `U` are outside `O`, each with at most `D` edges. So at most `eps |U|` edges are removed. Both ends of each edge that is left lie in `O`, and they have distance 1 in `X_i`, so they lie in the same `O_j`. So each part that is left is a single place outside `O` or lies in one `O_j`. Each `O_j` has diameter at most `f`, so at most `k = 1 + D + D^2 + ... + D^f` places. The number `k` depends on `eps` only, not on `i` and `U`. So `W` can be cut into small parts.

**2. The theorem.** By Theorem 2 of `small-separators-pretend-no-better-than-pieces` the rate `delta_W` of this family is at least `delta_P(Y)`, or infinite. Let `c < delta_P(Y)`. As `delta_W = lim - log a_W(r)/r`, there is an `r_0` with `a_W(r) < e^(-c r)` for all `r >= r_0`. Each `X_i` is in `W`, so `s_(X_i)(r) <= a_W(r)`. QED

**3. The corollary.** If the networks had property A together, then for all `i` with `r_i >= r_0` the theorem would give `s_(X_i)(r_i) < e^(-c r_i)`, a contradiction. Property A passes to spaces that are coarsely embedded, and a finitely generated group is exact exactly if its Cayley graph has property A (N. Higson and J. Roe; E. Guentner and J. Kaminker; N. Ozawa). QED

**4. Sharpness for trees.** Let `d >= 3`. The finite trees with at most `d` neighbours at each place embed, with their distances, in the infinite tree with `d` neighbours. This tree has property A, with bounds that hold for all its subsets. So a coarse disjoint union of such finite trees has property A. By Theorem 1 of `small-separators-pretend-no-better-than-pieces` they reach, for each `r`, every share below `(d-1)^(-r)`. Let `c > log(d-1)`. For each `i` choose such a tree with `s(i) >= e^(-c i)`. These trees have property A together. QED

**5. Sharpness for hyperbolic groups.** Let `Y` be a Cayley graph of a hyperbolic group with growth rate `v > 0`, `o` a place, and `m` a whole number such that in each triangle of shortest ways each side has distance at most `m` from the union of the two others. Let `P` be the ball of radius `R >= m` around `o`.

*Inside `P` the ways are hardly longer than in `Y`.* Let `x, y` be in `P`. Go from `x` by `m` steps along a shortest way to `o` (or to `o` itself, if it is nearer), and call the end `x'`; the same for `y` and `y'`. Then `x'` and `y'` have distance at most `R - m` from `o`, and so has each place on the shortest ways from them to `o`. So each place on a shortest way from `x'` to `y'` has distance at most `R` from `o` and lies in `P`. So `x` and `y` are joined inside `P` by a way of length at most `2m + |x' y'| <= |x y| + 4m`, where `|x y|` is the distance in `Y`.

So each ball, with its own distances, lies in `Y` up to an additive error `4m`, the same for all `R`. `Y` has property A (hyperbolic groups have finite asymptotic dimension). So the balls have property A together.

*The share.* By a theorem of M. Coornaert there is a `K` with `K^(-1) e^(v n) <= |B_n| <= K e^(v n)` for all `n`. The places at distance at most `R - r` from `o` are deceived up to `r` in `P`. Their share is at least `|B_(R-r)|/|B_R| >= K^(-2) e^(-v r)`. Let `c > v`. With `R = 2r` this is at least `e^(-c r)` for all large `r`. QED
