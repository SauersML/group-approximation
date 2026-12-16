---
rg: 2
id: adding-bridges-makes-every-infinite-graph-fast-proof
kind: route
title: Join rooms with three doors like a tree; for the exact value build the bridges one after another, each landing far from all earlier ones, and sum Green functions over the tree of copies
target: adding-bridges-makes-every-infinite-graph-fast
requires: []
---

## 1. Rooms joined like a forest

**Lemma 1.** *Let `X` be a graph whose vertex set is divided into finite sets, called rooms, with at most `M` vertices each. Let each room be connected by edges of `X` inside the room. Let `B` be a set of further edges of `X` that is a matching. Suppose that the graph whose vertices are the rooms and whose edges are the elements of `B` is a forest (without loops and multiple edges) in which each room has degree at least 3. Then `|∂A| ≥ |A|/(4M²)` for every finite set `A` of vertices of `X`.*

*Proof.* Let `A` be not empty, and let `m` be the number of rooms that meet `A`. Then `m ≥ |A|/M`. A room is *partial* if it meets `A` but does not lie in `A`. Each partial room contains an edge of `∂A`, since it is connected. So if there are more than `m/(4M)` partial rooms, then `|∂A| ≥ m/(4M) ≥ |A|/(4M²)`. Otherwise there are `f ≥ m − m/(4M) ≥ 3m/4` full rooms, that is, rooms contained in `A`. In a forest at most `f − 1` edges join two of these rooms, and the sum of their degrees is at least `3f`. So at least `3f − 2(f − 1) > f ≥ 3m/4` elements of `B` join a full room with a room that is not full. The other end of such an edge lies in `A` only if it lies in a partial room. The partial rooms have together at most `M · m/(4M) = m/4` vertices, and `B` is a matching. So at least `m/2 ≥ |A|/(4M²)` elements of `B` lie in `∂A`. ∎

**Lemma 2.** *Let `G` be an infinite connected graph with all degrees at most `Δ`, and let every ball of radius `r` contain a point of `E`, where `r ≥ 0` is an integer. Then the vertex set of `G` can be divided into rooms of bounded size, each connected and with at least three points of `E`.*

*Proof.* Let `s = 6r + 2`, and let `N` be a maximal set of vertices with pairwise distances at least `2s + 1`. It is infinite and countable. Order it in some way like the natural numbers. Give each vertex to the nearest point of `N`, and if there are several nearest points, to the first of them. If `v` belongs to `n`, then all vertices on a shortest path from `v` to `n` belong to `n`: if a vertex `w` on it were at least as near to an earlier point `n′`, or nearer to any `n′`, then the same would hold for `v`. So the rooms are connected. By maximality each vertex has distance at most `2s` from `N`, so a room has at most `1 + Δ + … + Δ^{2s}` vertices. The room of `n` contains the ball of radius `s` around `n`, since points of `N` have distance at least `2s + 1`. Since `G` is infinite, connected and has finite degrees, there is a shortest path of length `s` that starts in `n`. Its points with distance `r`, `3r + 1`, `5r + 2` from `n` have pairwise distances at least `2r + 1`. So the balls of radius `r` around them are disjoint. They lie in the ball of radius `6r + 2 = s` around `n`, and each contains a point of `E`. ∎

**Proof of part 1.** Take rooms as in Lemma 2. There are infinitely many rooms. Choose three points of `E` in each. Choose a bijection between the rooms and the vertices of the 3-regular tree, and for each room a bijection between its three points and the three edges at the corresponding vertex. For each edge of the tree join the two points that belong to it by a bridge. These bridges form a matching `B`, and by Lemma 1 `|∂A| ≥ |A|/(4M²)` in `G + B`, where `M` is a bound for the size of the rooms. So `G + B` is fast. ∎

## 2. Holes

**Proof of part 2.** For a finitely supported function `f ≠ 0` on the vertices of a graph let `q(f) = Σ_{(u,v)} f(u)f(v) / Σ_u deg(u) f(u)²`, where the first sum is over all oriented edges. Since the simple random walk is reversible with respect to the degrees, `ρ` is the supremum of `q(f)` over all such `f`. Let `ε > 0`, and let `f` be such a function on `G` with `q(f) ≥ ρ(G) − ε`. Its support lies in a ball of some radius `R` around a vertex `o`. Since `E` is not spread evenly, there is a vertex `o′` such that the ball of radius `R` around `o′` contains no point of `E`. Let `γ` be an automorphism of `G` with `γo = o′`. The function `f ∘ γ⁻¹` is supported in a set without ends of bridges. There the degrees in `G + B` are those in `G`, and all edges at these points are edges of `G`. So `q(f ∘ γ⁻¹)` is the same in `G + B` as in `G`, and it is equal to `q(f)`. Hence `ρ(G + B) ≥ ρ(G) − ε`. ∎

(The statement on coin flips: an infinite transitive graph contains infinitely many disjoint balls of radius `r`, with the same finite number of points. Each of them has the same positive probability to contain no permitted place, independently. So with probability one there is such a ball, for every `r`.)

## 3. The tree of copies

Let `G` be transitive of degree `d`, with distance `d_G`, and let `B` be a perfect matching. We write `v′` for the partner of `v`. Let `Ĝ` be the graph whose vertices are all finite sequences

`(b_1, …, b_m; v)`,  `m ≥ 0`, `b_i, v` vertices of `G`, with `b_{i+1} ≠ b_i′` for `1 ≤ i < m`.

The sequences with fixed `(b_1, …, b_m)` form a *copy* of `G`: `(b_1, …, b_m; v)` and `(b_1, …, b_m; w)` are joined if `v`, `w` are joined in `G`. The vertex `(b_1, …, b_m; v)` with `v ≠ b_m′` (or `m = 0`) is joined by a bridge to `(b_1, …, b_m, v; v′)`. So each vertex has exactly one bridge, and the copies are joined like the vertices of a tree. The vertex `v` at the end is the *label*. Forgetting everything except the label is a covering map `π: Ĝ → G + B`.

`Ĝ` is the tree of copies from the statement. This graph does not depend on `B`, and it is transitive: given two such graphs, or twice the same one, and a vertex in each, take an isomorphism between the copies of these vertices that maps one to the other; it exists since `G` is transitive. Then extend it from copy to copy: if `u` is mapped to `w`, then the partner of `u` has to go to the partner of `w`, and this extends to an isomorphism of their copies. In the same way there is for any two copies an automorphism of `Ĝ` that takes one to the other and preserves all labels in the whole graph: take the map that preserves labels at each step.

*`ρ̂ := ρ(Ĝ) < 1`.* Divide `G` into rooms as in Lemma 2 with `E` the set of all vertices and `r = 0`, and each copy in the same way. The bridges form a matching, each room has at least three of them, and a closed path of rooms without repeated bridges would give a closed path of copies without repeated bridges, which is impossible in a tree. So Lemma 1 applies.

*`ρ(G + B) ≥ ρ̂`.* Let `p̂_n` be the transition probabilities of `Ĝ`. For `x̂` over `x` we have `p_n(x, x) = Σ_{v̂ ∈ π⁻¹(x)} p̂_n(x̂, v̂) ≥ p̂_n(x̂, x̂)`.

### Green functions of the tree of copies

Let `R = 1/ρ̂`, `Q_z(u, v) = Σ_n p̂_n(u, v) zⁿ` for `0 < z ≤ R`, with values in `[0, ∞]`, and let `F_z(u, v) = Σ_n f_n(u, v) zⁿ`, where `f_n(u, v)` is the probability that the walk from `u` is in `v` at time `n` for the first time, with `F_z(v, v) = 1`. Then `Q_z(u, v) = F_z(u, v) Q_z(v, v)`. Since `Ĝ` is regular and transitive, `p̂_n(u, v) = p̂_n(v, u)`, and `Q_z(v, v)` does not depend on `v`. We use the following facts.

(a) *`F_z ≤ 1` and `F_z(u, v) = F_z(v, u)` for `0 < z ≤ R`.* For `z < R` we have `Q_z(v, v) < ∞`, and `Q_z(u, v)` is an entry of the operator `(1 − zP)⁻¹` on `ℓ²`, which is positive, since `P` is symmetric with norm `ρ̂` and `zρ̂ < 1`. So `Q_z(u, v)² ≤ Q_z(u, u) Q_z(v, v)`, which gives `F_z ≤ 1`. The symmetry is clear. Let `z → R`.

(b) *`Q_R(v, v) < ∞`.* Suppose that this is infinite. Fix `v` and let `h(u) = F_R(u, v)`, so `h(v) = 1` and `0 < h ≤ 1`. By looking at the first step, `(Ph)(u) = ρ̂ h(u)` for `u ≠ v`. Moreover `R (Ph)(v)` is the generating function at `R` of the first return to `v`, which is `1`, since `Q_R(v, v) = ∞`. (For `z < R` one has `Q_z(v, v) = 1/(1 − U_z)` with the generating function `U_z` of the first return; let `z → R`.) So `Ph = ρ̂h` everywhere, and `p^h(u, w) = p̂(u, w) h(w)/(ρ̂ h(u))` are the transition probabilities of an irreducible Markov chain. Its Green function at `v` is `Q_R(v, v) = ∞`, so it is recurrent, and from `v` it reaches each `w` with probability `1`. This probability is `F_R(v, w) h(w)/h(v)`. Since `F_R ≤ 1`, `h ≤ 1` and `h(v) = 1`, we get `h(w) = 1` for all `w`. Then `Ph = h`, so `ρ̂ = 1`, a contradiction.

(c) *Let `φ(D)` be the supremum of `F_R(u, v)` over all `u, v` with distance at least `D` in `Ĝ`, for real `D ≥ 0`. Then `φ ≤ 1`, `φ` does not increase, and `φ(D) → 0` for `D → ∞`.* By the inequality of Cauchy and Schwarz `p̂_{2m}(u, v) ≤ p̂_{2m}(o, o)`, where `o` is any vertex, and so also `p̂_{2m+1}(u, v) ≤ p̂_{2m}(o, o)`. If the distance is at least `D`, then `F_R(u, v) ≤ Q_R(u, v) = Σ_{n ≥ D} p̂_n(u, v) Rⁿ`, and this is at most the tail of a convergent series that does not depend on `u, v`, by (b).

(d) *`S(z) := Σ_v F_z(o, v)² < ∞` for `z < R`.* Indeed `F_z ≤ Q_z`, and `Σ_v Q_z(o, v)² = Σ_{m,n} p̂_{m+n}(o, o) z^{m+n} = Σ_n (n + 1) p̂_n(o, o) zⁿ < ∞`.

(e) *If every path from `u` to `v` goes through `w`, then `F_z(u, v) = F_z(u, w) F_z(w, v)`.*

For vertices `a, b` of `G` let `g_z(a, b)` be the value `F_z(u, v)` for the vertices `u, v` with labels `a, b` in one copy. It does not depend on the copy, by the automorphisms that preserve labels. We have `g_z(a, b) = g_z(b, a) ≤ 1`. The distance of `u` and `v` in `Ĝ` is `d_G(a, b)`, since a path that leaves a copy has to come back over the same bridge. So `g_z(a, b) ≤ φ(d_G(a, b))`.

## 4. Round trips

**Lemma 3.** *Call a sequence `(b_1, …, b_t)`, `t ≥ 1`, of vertices of `G` a **round trip** if `b_{i+1} ≠ b_i′` for `i = 1, …, t`, where `b_{t+1} = b_1`. Let `C` be the sum of `∏_{i=1}^t φ(d_G(b_i′, b_{i+1})/2)` over all round trips. If `C < ∞`, then `ρ(G + B) = ρ̂`.*

*Proof.* Let `z < R`, let `x` be a vertex of `G`, and `x̂ = (; x)`. We show that `Σ_{v̂ ∈ π⁻¹(x)} Q_z(x̂, v̂) < ∞`. This sum is `Σ_n p_n(x, x) zⁿ`. So we get `ρ(G + B) ≤ 1/z` for all `z < R`, hence `ρ(G + B) ≤ ρ̂`.

Let `v̂ = (b_1, …, b_m; x)` with `m ≥ 1`, and `a_i = b_i′`. Every path from `x̂` to `v̂` goes from `x` to `b_1` in the first copy, over the bridge to `a_1`, in the next copy to `b_2`, and so on, and in the last copy from `a_m` to `x`. By (e) and since `F_z ≤ 1` for the bridges,

`F_z(x̂, v̂)` is the product of `g_z(x, b_1), g_z(a_1, b_2), …, g_z(a_{m−1}, b_m), g_z(a_m, x)` and of `m` factors for the bridges.

Let `j ≥ 0` be the largest number such that `b_{m+1−i} = a_i` for `i = 1, …, j`. *Then `2j < m`.* Otherwise, if `m` is even, take `i = m/2`: then `b_{i+1} = a_i = b_i′`, which is forbidden. If `m` is odd, take `i = (m+1)/2`: then `b_i = b_i′`, which is impossible. So the way begins with a *tail* `(b_1, …, b_j)`, and at the end the same tail is walked back. In between there is the sequence `(b_{j+1}, …, b_{m−j})`. It is a round trip: the condition for the last index says `b_{j+1} ≠ a_{m−j}`, that is, `b_{m−j} ≠ a_{j+1}`, and this holds since `j` is maximal. Let `y = a_j`, or `y = x` if `j = 0`, and let `ŷ = (b_1, …, b_j; y)`. The factors of the tail and of the way back over the tail are the same, by the symmetry of `g_z` and of the bridges. They give `F_z(x̂, ŷ)²`. In the middle the walk goes from `y` to `b_{j+1}`, and at the end from `a_{m−j}` to `b_{m−j+1} = a_j = y` (or to `x = y`, if `j = 0`). So

`F_z(x̂, v̂) ≤ F_z(x̂, ŷ)² · g_z(y, b_{j+1}) g_z(a_{m−j}, y) · ∏_{i=j+1}^{m−j−1} g_z(a_i, b_{i+1})`.

One of the distances from `y` to `b_{j+1}` and to `a_{m−j}` is at least half of `d_G(a_{m−j}, b_{j+1})`. So the two middle factors have a product of at most `φ(d_G(a_{m−j}, b_{j+1})/2)`. The other factors are at most `φ(d_G(a_i, b_{i+1})) ≤ φ(d_G(a_i, b_{i+1})/2)`. So we have the product that belongs to the round trip in Lemma 3. For a given round trip different `v̂` have different tails, hence different `ŷ`. So by (d) the sum of `F_z(x̂, v̂)` over all `v̂ ∈ π⁻¹(x)` is at most `1 + S(z) C`. Here the `1` is for `v̂ = x̂`, the only point of `π⁻¹(x)` with `m = 0`. Multiply by `Q_z(x̂, x̂) < ∞`. ∎

## 5. Bridges that land far away

**The construction.** Choose numbers `D_1, D_2, …` with

`φ(D_k/2) ≤ 2^{−5k−2}`  for all `k ≥ 1`,

which is possible by (c). They depend only on `G`. Number the vertices of `G`. In step `k` let `x_k` be the first vertex that is not yet an end of a bridge, and let `y_k` be a vertex that has distance at least `D_k` from `x_1, …, x_k, y_1, …, y_{k−1}` and is different from all of them. It exists, since `G` is infinite and has finite degrees. Build the bridge `{x_k, y_k}`. In the end each vertex has exactly one bridge, and this is the perfect matching `B`. We show `C ≤ 1`.

**Costly moves.** Let `(b_1, …, b_t)` be a round trip, `a_i = b_i′`. The *`i`-th crossing* goes from `b_i` to `a_i` over the bridge with number `k_i`. It is *up* if `b_i = x_{k_i}`, `a_i = y_{k_i}`, and *down* if it is the other way round. After it comes the *`i`-th move*, from `a_i` to `b_{i+1} ≠ a_i`. All indices are cyclic, so `t + 1` means `1`. Let `κ = max(k_i, k_{i+1})`. The move is *costly* if `y_κ` is one of the points `a_i`, `b_{i+1}`, and then `κ` is its *price number*. The other point is then `x_κ` or an end of a bridge with a smaller number, so `d_G(a_i, b_{i+1}) ≥ D_κ`, and the factor of this move is at most `φ(D_κ/2)`. If `k_i = k_{i+1}`, the move is costly, since `a_i` and `b_{i+1}` are different. A move that is not costly is *free*, and its factor is at most 1. There are two kinds of free moves.

- *(U)* `k_i < k_{i+1}` and `b_{i+1} = x_{k_{i+1}}`: the next crossing is up.
- *(D)* `k_i > k_{i+1}` and `a_i = x_{k_i}`: the crossing before the move is down.

A move of kind U is never followed directly by a move of kind D, since the crossing between them would be up and down. So in a series of free moves first come moves of kind D and then moves of kind U. *Each round trip has a costly move:* otherwise all moves would be of the same kind, and going around the numbers `k_i` would always decrease or always increase.

**Counting.** Look at the crossings between two consecutive costly moves with price numbers `p` and `q` (these may be the same move, if there is only one). There is at least one such crossing. The numbers of the first and of the last of them are at most `p` and `q`. In between all moves are free, so the numbers first decrease strictly and then increase strictly. The numbers up to the smallest one form a nonempty subset of `{1, …, p}`, and the numbers after it a subset of `{1, …, q}`. These two sets determine all numbers. The direction of each crossing except the one with the smallest number is determined too: before it the crossings are down, after it they are up. So there are at most `2^{p+q+1}` possibilities for the series of crossings, and it consists of at most `p + q` crossings. A crossing determines its point `b_i`.

Consider first the round trips whose last move is costly. Suppose there are `c ≥ 1` costly moves, with price numbers `κ_1, …, κ_c` in this order. There are at most `∏_j 2^{2κ_j + 1}` such round trips. Every round trip arises from one of these by a cyclic shift. The number `t` of shifts is at most `2(κ_1 + … + κ_c) ≤ 2^{2(κ_1 + … + κ_c)}`. So

`C ≤ Σ_{c ≥ 1} ( Σ_{κ ≥ 1} 2^{4κ+1} φ(D_κ/2) )^c ≤ Σ_{c ≥ 1} ( Σ_{κ ≥ 1} 2^{−κ−1} )^c = Σ_{c ≥ 1} 2^{−c} = 1`.

By Lemma 3 `ρ(G + B) = ρ̂`. This proves part 3. ∎

## 6. The line

For `G = ℤ` the tree of copies is the 3-regular tree. It is well known that its spectral radius is `ρ̂ = 2√2/3`, so `R = 3/(2√2)`. For neighbors `u, v` let `f = F_R(u, v)`. Looking at the first step and using (e) we get `f = (R/3)(1 + 2f²)`, that is, `2f² − 2√2 f + 1 = 0`, which has the only solution `f = 2^{−1/2}`. By (e) `F_R(u, v) = 2^{−n/2}` for vertices with distance `n`. So `φ(D) ≤ 2^{−D/2}` for all real `D ≥ 0`, and `φ(D_k/2) ≤ 2^{−D_k/4} = 2^{−5k−2}` for `D_k = 20k + 8`. In Section 5 the choice of `x_k` was only used to make sure that every vertex gets a bridge, which is assumed in part 4. The rest of the proof uses only the distances from `y_k`. ∎
