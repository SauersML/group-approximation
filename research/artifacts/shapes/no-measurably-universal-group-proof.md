# No countable group measurably contains every finitely generated group: proof

Proof of the claim `no-group-measurably-contains-every-fg-group`. Read once by a second AI agent; the paragraph "No dead ends" in section 4 repairs the gap that was found and has not been read yet.

The method of counting finite graphs against Osajda's labelling theorem is that of R. Tucker-Drob, https://arxiv.org/abs/2607.00963. All logarithms have base 2.

**External inputs.**

(O) Osajda, *Small cancellation labellings of some infinite graphs and applications*, Acta Math. 225 (2020), Theorem 2.7 and Lemma 3.1 (the lemma is due to Gromov, with proofs by Ollivier, https://arxiv.org/abs/math/0310022, Theorem 1, and Gruber). Let `Theta_1, Theta_2, ...` be finite connected graphs in which every vertex has degree at least 2 and at most `D`, with girth going to infinity and `diam Theta_i <= A girth Theta_i` for a constant `A`, and such that the integers `floor(girth(Theta_i)/6)` are larger than 1 and strictly increasing. Then there is a finitely generated group `K` with a finite generating set `S` such that every `Theta_i` is isometrically embedded in the Cayley graph of `K`.

(S) Every countable group is a subgroup of a simple group with two generators (P. Hall; Goryushkin; Schupp).

(F), (M), used only in section 6: Friedman's embedding theorem and Martin's theorem on cones, as quoted in Thomas's preprint, Theorems 1.5 and 1.6.

## 1. Many graphs of large girth

Let `k >= 8`, let `T = T_k` be the rooted binary tree of depth `k`, `V` its set of vertices, `n = |V| = 2^(k+1) - 1`. It has `2^k` leaves. Fix an order on `V`, and put `g = ceil(k/4)`.

**Lemma 1.** There is a set `F_k` of matchings `M` between leaves, each with exactly `2^(k-2)` edges, such that `log |F_k| >= (log n - 3) n/8`, and for `M` in `F_k` the graph `T u M` has degree at most 3, girth at least `k/4` and diameter at most `2k`.

*Proof.* Choose the edges of `M` one after the other. In each step let `u` be the first leaf that is not yet matched, and match it with a leaf `v` that is not yet matched and whose distance from `u` in the present graph is at least `g - 1`. A new cycle runs through `uv` and has length at least `g`; so all cycles have length at least `g`. The degree stays at most 3, since a leaf has degree 1 in `T`. During the first `2^(k-2)` steps at least `2^k - 2 * 2^(k-2) = 2^(k-1)` leaves are not matched. At distance at most `g - 2 <= k/4` from `u` there are at most `3 * 2^(k/4) <= 2^(k-2)` vertices. So there are at least `2^(k-2)` choices for `v` in each step. The matching determines the sequence of choices, because `u` is always the first free leaf. Hence `|F_k| >= (2^(k-2))^(2^(k-2))`. Since `n < 2^(k+1)`, we have `2^(k-2) > n/8` and `k - 2 > log n - 3`. The tree `T` is spanning and has diameter `2k`. QED

In particular `T u M` contains a cycle, and its diameter is at most 8 times its girth.

## 2. Few graphs have a good map

Let `G` be a countable group. Choose a proper length function on `G`: `|g| = |g^-1|`, `|gh| <= |g| + |h|`, `|g| = 0` only for `g = 1`, and the balls `B_L = {g : |g| <= L}` are finite. Such a function exists on every countable group. Put `d(g,h) = |g^-1 h|`; this is invariant under left multiplication.

**Definition.** Let `Theta` be a finite graph with `n` vertices, `delta >= 0`, `L, m >= 1`. A map `f : V(Theta) -> G` is *`(delta, L, m)`-good* if there are a set `V_0` of vertices and a set `E_0` of edges between vertices of `V_0`, such that at most `delta n` vertices are not in `V_0`, at most `delta n` edges are not in `E_0`, and

- `d(f(u), f(v)) <= L` for every edge `uv` in `E_0`;
- for each `v` in `V_0` there are at most `m` vertices `u` in `V_0` with `f(u) = f(v)`.

**Lemma 2.** Let `delta = 1/64`. For all `L`, `m` and all sufficiently large `k` there is an `M` in `F_k` such that `T_k u M` has no `(delta, L, m)`-good map to `G`.

*Proof.* We count the matchings `M` for which there is a good map `f`, with `V_0`, `E_0`. Let `r = floor(delta n)` and `b = |B_L|`. There are fewer than `n^2` pairs of leaves, so there are at most `n^(2r)` sets of at most `r` pairs. The matching `M` is determined by the following data.

(a) The set `M \ E_0`. It has at most `r` elements: at most `n^(2r)` choices.

(b) The sets `V_0` and `T n E_0`: at most `2^n * 2^n` choices.

(c) The graph `(V, T n E_0)` arises from a tree by removing at most `r` edges, so it is a forest with at most `r + 1` components. Choose a smallest set `M''` in `M n E_0` such that the forest `(V, T n E_0)` together with `M''` has the same components as the graph `(V, E_0)`. Then `|M''| <= r`: at most `n^(2r)` choices. Let `W` be the forest `(V, (T n E_0) u M'')`.

(d) In each component `C` of `W` let `v_C` be the first vertex, and put `f'(v) = f(v_C)^-1 f(v)` for `v` in `C`. Then `f'(v_C) = 1`. Every edge of `E_0` lies in one component, so `d(f'(u), f'(v)) = d(f(u), f(v)) <= L` for it. If one knows `W`, then `f'` is determined by the elements `f'(u)^-1 f'(v)` of `B_L` for the at most `n - 1` edges of `W`, directed away from the first vertices: at most `b^n` choices.

(e) The set `M n E_0`. Let `v` be a leaf. If `v` is matched by an edge `uv` in `E_0`, then `u` and `v` are in `V_0` and in the same component `C`, and `f'(u)` is in `f'(v) B_L`. On `C n V_0` the map `f'` takes each value at most `m` times. So for each `v` there are at most `mb` possible partners, or none: at most `(mb + 1)^n` choices.

Together there are at most `n^(4r) * C^n` such matchings, with `C = 4b(mb + 1)`. The logarithm is at most `(1/16) n log n + n log C`. By Lemma 1 the logarithm of `|F_k|` is at least `(1/8) n log n - 3n/8`. For large `k` this is larger. QED

**Lemma 3.** Let `X` be a graph of bounded degree and `x` a vertex of `X`. For all `L`, `m` and all sufficiently large `k` there is an `M` in `F_k` such that there is no map `f : V -> X` that sends the root of `T_k` to `x`, neighbours in `T_k u M` to points at distance at most `L`, and at most `m` vertices to each point.

*Proof.* Let `b` be the largest number of points in a ball of radius `L` in `X`; it is finite. Going from the root through the tree `T`, one sees that there are at most `b^n` maps that send the root to `x` and neighbours in `T` to distance at most `L`. Given `f`, each leaf has at most `mb` possible partners, or none. So at most `b^n (mb + 1)^n` matchings have such a map. For large `k` this is smaller than `|F_k|`. QED

## 3. Measure subgroups give good maps

Let `K` be a group with finite generating set `S`. We use the Cayley graph with edges between `k` and `sk`, for `s` in `S`. The map `k -> k^-1` identifies it with the graph with edges between `k` and `ks`.

**Lemma 4.** Let `K` be a measure subgroup of `G`. For each `delta > 0` there are `L`, `m` such that every finite subgraph `Theta` of degree at most 3 of the Cayley graph of `K` has a `(delta, L, m)`-good map to `G`.

*Proof.* Let `Omega` with measure `mu` be the space with the two actions, `Y` a fundamental domain of `G`, `Z` one of `K`. We may assume `mu(Y) = 1`. For `k` in `K` and almost every `y` in `Y` there are unique `a(k,y)` in `G` and `k.y` in `Y` with

`k y = a(k,y) (k.y)`.

The map `y -> k.y` is an action of `K` on `Y`, and it preserves `mu` on `Y`, since it is made of pieces of elements of `K x G`. As the actions commute, `k'k y = a(k,y) k'(k.y) = a(k,y) a(k',k.y) (k'.(k.y))`, so

(1) `a(k'k, y) = a(k,y) a(k', k.y)`.

For `w` in `Omega` let `N(w)` be the number of `k` in `K` with `k w` in `Y`. It is constant on orbits of `K`, and `int_Z N dmu = sum_k mu(Z n k^-1 Y) = sum_k mu(kZ n Y) = mu(Y) = 1`. So `N` is finite almost everywhere on `Z`, hence on `Omega`.

Fix `eps = delta/6`. Choose `L` such that `|a(s,y)| > L` holds only on a set of `y` of measure at most `eps`, for each `s` in `S`; and choose `m` such that `N(y) > m` holds only on a set of `y` in `Y` of measure at most `eps`. This is possible because `S` is finite and the functions are finite almost everywhere.

Let `Theta` be a finite subgraph of degree at most 3 with `n` vertices, so with at most `3n/2` edges. For `y` in `Y` let `f_y(k) = a(k,y)` for the vertices `k` of `Theta`. Call the vertex `k` bad for `y` if `N(k.y) > m`. Call the edge between `k` and `sk` bad for `y` if `|a(s,k.y)| > L` or if one of its ends is bad. Since `y -> k.y` preserves the measure, a vertex is bad with probability at most `eps`, and an edge with probability at most `3 eps`. So the expected number of bad vertices and bad edges together is at most `eps n + 3 eps * 3n/2 = 5.5 eps n < delta n`. Hence there is a `y`, outside the exceptional null sets, for which there are at most `delta n` bad vertices and bad edges. Let `V_0` and `E_0` be the sets of vertices and edges that are not bad for it.

For an edge in `E_0` between `k` and `sk`, (1) gives `f_y(sk) = f_y(k) a(s, k.y)`, so `d(f_y(k), f_y(sk)) = |a(s,k.y)| <= L`.

Let `k` be in `V_0` and `g = f_y(k)`. If `f_y(k') = g`, then `k' y` is in `gY`, so `k' (g^-1 y) = g^-1 k' y` is in `Y`. Therefore the number of such `k'` is at most `N(g^-1 y)`. Now `k (g^-1 y) = g^-1 k y = k.y`, so `g^-1 y` and `k.y` are in the same orbit of `K`, and `N(g^-1 y) = N(k.y) <= m`. So `f_y` is `(delta, L, m)`-good. QED

## 4. Proof of the theorem

Make a list of all *tasks* of the following two kinds; there are countably many. Kind 1: a triple `(G_j, L, m)`. Kind 2: a quadruple `(X_j, x, L, m)` with a vertex `x` of `X_j`. Here `L`, `m` are positive integers. For each `G_j` fix a proper length function.

For the `i`-th task choose `k_i` and `M_i` in `F_(k_i)` as follows, and put `Theta_i = T_(k_i) u M_i`. For kind 1, `Theta_i` has no `(1/64, L, m)`-good map to `G_j` (Lemma 2). For kind 2, `Theta_i` has no map to `X_j` as in Lemma 3. In both cases `k_i` can be taken as large as we like, so we can arrange that the integers `floor(ceil(k_i/4)/6)` are larger than 1 and strictly increasing.

*No dead ends.* (O) needs graphs without vertices of degree 1, but `Theta_i` has leaves of the tree that are not matched. Put `c_i = ceil(k_i/4)`. To each such leaf glue a new cycle of length `c_i` at one vertex, and call the result `Theta_i^+`. It is connected, and all degrees are 2 or 3. A simple cycle in it is one of `Theta_i` or a new one, so its girth is `c_i`, by the proof of Lemma 1. Its diameter is at most `2k_i + c_i <= 9 c_i`. And `Theta_i` is isometrically embedded in it, because each new cycle is attached at one vertex. So (O) applies to the graphs `Theta_i^+` and gives a finitely generated group `K` whose Cayley graph contains all `Theta_i^+`, and with them all `Theta_i`.

1. If `K` is a measure subgroup of `G_j`, take `L`, `m` from Lemma 4 for `delta = 1/64`, and let `i` be the number of the task `(G_j, L, m)`. By Lemma 4 the graph `Theta_i` has a good map to `G_j`. Contradiction.

2. Let `f` be a regular map from `K` to `X_j` with constants `L`, `m`. Let `x = f(1)`, and let `i` be the number of the task `(X_j, x, L, m)`. The Cayley graph of `K` is homogeneous. So we can move `Theta_i` in it such that the root of `T_(k_i)` becomes the identity. Then `f` restricted to `Theta_i` is a map as in Lemma 3. Contradiction.

*Simple groups with two generators.* Let `K < K'`. If `K'` is a measure subgroup of `G`, so is `K`: if `Z'` is a fundamental domain for `K'` and `R` a set of representatives of the cosets `Kc`, then the union of the sets `cZ'`, `c` in `R`, is one for `K`. If `K'` is finitely generated and has a regular map to `X`, so has `K`: the inclusion of `K` in `K'` is injective and Lipschitz. So by (S) we may replace `K` by a simple group with two generators that contains it. QED

## 5. The examples of measure subgroups, and the first consequences

*Subgroups of measure equivalent groups.* Let `H` be measure equivalent to `G` and `K < H`. The space of the equivalence, with the action of `K x G`, shows that `K` is a measure subgroup of `G`; the fundamental domain of `K` is made from that of `H` as above. So by the theorem no `G`, and no countable family of groups `G`, is me-universal.

*Orbits inside orbits.* Let `K` and `G` act freely on a probability space `Y` and preserve the measure, and let the `K`-orbits be contained in the `G`-orbits. Write `k y = c(k,y) y` with `c(k,y)` in `G`. On `Y x G` let `G` act by `h (y,g) = (y, g h^-1)`, and `K` by `k (y,g) = (k y, c(k,y) g)`. The actions commute, are free and preserve the measure. `Y x {1}` is a fundamental domain for `G`, of measure 1. Each orbit of `K` meets each set `Y x {h}` at most once: `c(k,y) g = h` determines `c(k,y)`, so `k y`, so `k`. Number the elements of `G`, and choose in each orbit of `K` the point with the smallest number in the second coordinate. This is a measurable fundamental domain for `K`.

*Coarse embeddings.* A coarse embedding of a connected graph of bounded degree is regular: neighbours go to bounded distance, and points with the same image have bounded distance, so there is a bounded number of them. So no graph of bounded degree with countably many points contains all finitely generated groups coarsely.

*The tower.* Let `b` be a countable ordinal and let `G_a` be chosen for all `a < b`. Take `K` from the theorem for the list of the groups `G_a` and their Cayley graphs. By (S) there is a group `G_b` with two generators that contains the free product of `K` and all `G_a`, `a < b`. If `G_b` were a measure subgroup of `G_a`, or had a regular map to it, the same would hold for `K`.

## 6. Numbers do not see size

Let `psi` be a Borel function on the space of marked finitely generated groups, with values in a standard Borel space, for instance in sequences of real numbers, with `psi(H) = psi(H')` for isomorphic `H`, `H'`. By (F) there is a Borel map `phi` from sets of natural numbers to marked finitely generated groups, such that `phi(A)` and `phi(B)` are isomorphic if `A` and `B` have the same Turing degree, and such that every finitely generated group whose word problem is computable from `A` is a subgroup of `phi(A)`. The function `psi(phi(A))` depends only on the degree of `A`. By (M) it has a constant value `r` for all `A` that compute some fixed set `A_0`. For each finitely generated `K` there is such an `A` that also computes the word problem of `K`. So:

(2) every finitely generated group is a subgroup of a finitely generated group `H` with `psi(H) = r`.

This is Thomas's argument for his Theorem 1.3. Now suppose that the set `{psi = r}` were covered by the measure equivalence classes of `G_1, G_2, ...` and the quasi-isometry classes of `G'_1, G'_2, ...`. Take `K` from the theorem for the groups `G_j` and the Cayley graphs of the `G'_j`, and `H` from (2). If `H` is measure equivalent to `G_j`, then `K` is a measure subgroup of `G_j`. If `H` is quasi-isometric to `G'_j`, then the inclusion of `K` in `H` followed by a quasi-isometry is a coarse embedding of `K` in `G'_j`, so a regular map. Both are impossible.
