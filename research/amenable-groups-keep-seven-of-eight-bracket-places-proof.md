---
rg: 2
id: amenable-groups-keep-seven-of-eight-bracket-places-proof
kind: route
title: Tile the pairs row-column, row-symbol and column-symbol by large invariant tiles, match the tiles by the nibble, and complete the square with Ryser's theorem
target: amenable-groups-keep-seven-of-eight-bracket-places
requires:
  - bracket-rule-costs-only-at-two-neighbouring-letters
  - abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center
---
We write [B] for the proof page of `bracket-rule-costs-only-at-two-neighbouring-letters`, and use its block construction (2), its corner with unit, and the lemma in its Part 2.

A *partial Latin square* on a finite set `K` is a set `P` of triples `(u,z,w)` in `K^3` (row, column, symbol) such that two different triples of `P` agree in at most one coordinate. It is a Latin square if `|P| = |K|^2`. We then write `w = B(u,z)`.

**Known theorems.**

- *(Tilings; Downarowicz, Huczek, Zhang, arXiv:1502.02413)* Let `Gamma` be an infinite countable amenable group, `E` a finite subset and `c > 0`. There are finite subsets `S_1, ..., S_m` of `Gamma` (*shapes*) with `|{s in S_l : gs not in S_l}| <= c|S_l|` for all `g` in `E` and all `l`, and a partition of `Gamma` into sets of the form `S_l g`.
- *(Matchings; Pippenger; see N. Alon, J. Spencer, The Probabilistic Method, Theorem 4.7.1)* For all `C >= 1` and `a > 0` there are `b > 0` and `D_0` such that the following holds. Let `H` be a 3-uniform hypergraph with `v` vertices and `D >= D_0`, such that all but `bv` vertices have a degree between `(1-b)D` and `(1+b)D`, all degrees are at most `CD`, and any two vertices lie together in at most `bD` edges. Then `H` has a matching (a set of disjoint edges) that covers all but `av` vertices. (The book speaks of hypergraphs without vertices of degree 0 and gives a cover by at most `(1+a')v/3` edges. Leave out the few vertices of degree 0. The edges of the cover have at most `(1+a')v` places, so at most `2a'v` edges meet another edge of the cover. Delete these.)
- *(Ryser 1951)* An `r x r` array with symbols from a set of `N` symbols, no symbol twice in a row or column, is a part of a Latin square of order `N` if every symbol occurs in it at least `2r - N` times.
- *(Edge colourings; König, de Werra, McDiarmid)* The edges of a bipartite graph with all degrees at most `m` can be coloured with `m` colours, such that edges with a common end have different colours and the numbers of edges of any two colours differ by at most 1.

## Step 1. Completing a square that is almost full

**Lemma 1.** For every `h > 0` there are `g > 0` and `n_0` such that the following holds. Let `P` be a partial Latin square on a set `K` with `n >= n_0` elements and `|P| >= (1-g)n^2`. Then there are a set `K'` that contains `K`, `|K'| <= (1+h)n`, and a Latin square `B` on `K'` such that `|B ∩ P| >= (1-h)n^2`.

*Proof.* Let `g > 0` be small, depending on `h`, and then `n` large, depending on `g`. Let `b` be the least integer with `b >= g^(1/2) n`. For a row, column or symbol `v` let `p(v)` be the number of triples of `P` that contain it; so `p(v) <= n`. As the numbers `n - p(v)` add up to at most `gn^2` over all rows, at most `b` rows have `p(v) < n - b`, and the same holds for columns and for symbols. Delete `b` rows, `b` columns and `b` symbols, among them all these. Let `U`, `Z`, `W` be the remaining sets, `n' = n - b` the number of elements in each, and `P'` the set of the triples of `P` in `U x Z x W`. For `v` in one of the three sets let `p'(v)` be the number of triples of `P'` that contain it. A row lies in at most one triple with a given column or symbol, so `n' >= p'(v) >= n - b - 2b = n' - 2b`; the same for columns and symbols.

Let `m` be the least integer with `m >= 2(bn')^(1/2)`. For small `g` we have `3b <= m <= n'`. Put `t = (m - 3b)/n'` and keep each triple of `P'` with probability `1 - t`, independently. Let `P''` be the set of those that are kept, and `p''(v)` the numbers for `P''`. The mean of `n' - p''(v)` is `n' - (1-t)p'(v)`, which is at least `tn'` and at most `tn' + 2b = m - b`. For large `n` we have `b >= g^(1/2)n`, much more than `(n log n)^(1/2)`, so with probability near 1

(1) `n' - p''(v) <= m` for all rows, columns and symbols `v`, and `n'^2 - |P''| >= tn'^2 - bn' = (m - 4b)n' >= m(n' - m)`,

where the last step is `m^2 >= 4bn'`. Fix such a `P''`.

Now fill the `U x Z` array. Cells `(u,z)` that occur in `P''` get their symbol from `W`. The empty cells form a bipartite graph between `U` and `Z` with all degrees at most `m` by (1). Colour its edges with `m` new symbols as in the theorem on edge colourings. The array is now full, with `N = n' + m` symbols and none twice in a row or column. A symbol `w` of `W` occurs `p''(w) >= n' - m = 2n' - N` times by (1). The new symbols occur nearly equally often, `(n'^2 - |P''|)/m >= n' - m` times on average, so each at least `n' - m` times. By Ryser's theorem the array is part of a Latin square of order `N`.

Since `m >= b`, `N >= n`. Let `K'` be a set of `N` elements that contains `K`. The rows of `U`, the columns of `Z` and the symbols of `W` keep their names in `K`; the other rows, columns and symbols get the remaining names from `K'` in any way. This gives `B` with `P''` contained in `B`. As `g -> 0`, `m/n -> 0`, so `N <= n + m <= (1+h)n`, and `|P''| >= (1-h)n^2`, since `|P''| = sum p''(u) >= n'(n' - m)`. QED

## Step 2. Partial Latin squares with symmetries

It is enough to treat infinite countable `G`: replace `G` by the group generated by `F`, which is amenable as a subgroup of `G`, and if this is finite, take this group itself as the square. Let `Gamma = G x G x G`. It is amenable. Let `X = G x G`, and let `Gamma` act on three copies of `X`:

- on rows `u = (x,y)` by `(g_1, g_2, g_3)u = (g_1 x, g_2 y)`,
- on columns `z = (x,y)` by `(g_1, g_2, g_3)z = (g_2 x, g_3 y)`,
- on symbols `w = (x,y)` by `(g_1, g_2, g_3)w = (g_1 x, g_3 y)`.

On triples `(u,z,w)` it acts in all coordinates at once. *`Gamma` acts freely on the pairs (row, column), on the pairs (row, symbol) and on the pairs (column, symbol)*, since each of the three `g_i` acts by left multiplication on one of the coordinates of each pair.

For `a` in `G` let `s(a)(x,y) = (ax, y)` and `t(a)(x,y) = (x, a^(-1)y)`. Then `s(a)s(b) = s(ab)`, `t(c)t(b) = t(bc)`, and all `s(a)` commute with all `t(c)`.

**Lemma 2.** Let `E` be a finite subset of `Gamma` and `h > 0`. For every finite subset `T` of `G` that is sufficiently large and sufficiently invariant under left multiplication there is a partial Latin square `P` on `K = T x T` with `|P| >= (1-h)|K|^2`, such that for every `g` in `E` and all but `h|K|^2` triples `p` of `P` also `gp` is in `P`.

*Proof.* Take shapes `S_1, ..., S_m` in `Gamma` for `E` and `c = h`, and a tiling. Replacing `S_l` by some `S_l g` we may assume that every shape contains 1. Consider all functions `q: Gamma -> {0, 1, ..., m}` such that the sets `S_l g`, for all `l >= 1` and `g` with `q(g) = l`, form a partition of `Gamma`, each part occurring once. There is such a function: for each tile of the given tiling choose one way to write it as `S_l g`; two different tiles get different `g`, since `g` is in `S_l g`. These functions form a closed subset of `{0,...,m}^Gamma` that is invariant under right translation. It is compact and not empty and `Gamma` is amenable, so it carries an invariant probability measure, *the random tiling*. Let `q_l` be the probability of `q(g) = l`; it does not depend on `g`. The element 1 lies in exactly one of the sets, and it lies in `S_l g` exactly if `g = s^(-1)` with `s` in `S_l`. So

(2) `sum_l q_l |S_l| = 1`.

We leave out the shapes with `q_l = 0`.

*Tiling the pairs.* Let `O` be one of the three sets of pairs. In every orbit of `Gamma` in `O` choose a base point `o`, take a random tiling, independent for all orbits and all three sets, and call `go` an *`l`-centre* if `q(g) = l`. Then the sets `S_l p`, for the `l`-centres `p` in `O`, `l = 1, ..., m`, form a partition of `O`, as the action is free. By invariance the law does not depend on the base points. So each `p` in `O` is an `l`-centre with probability `q_l`, and pairs from different orbits are independent.

*The hypergraph.* Let `S` be a finite subset of `G` that contains 1 and all coordinates of all elements of all `S_l`, let `T° = {x in T : Sx in T}` and `K° = T° x T°`. If `T` is sufficiently invariant, then `|T°|/|T|` is as near to 1 as we like. If `p` is in `(K°)^3` and `s` in `S_l`, then `sp` is in `K^3`. Let `n = |K|`, `n° = |K°| = |T°|^2`. For each `l` let `H_l` be the hypergraph whose vertices are the `l`-centres in `K° x K°`, for each of the three sets of pairs. For each triple `(u,z,w)` in `(K°)^3` whose three pairs `(u,z)`, `(u,w)`, `(z,w)` are all `l`-centres it has the edge that consists of these three vertices.

- *Codegrees.* Two pairs of different kinds, for example `(u,z)` and `(u,w)`, determine the triple, and two of the same kind are in no common edge. So two vertices lie in at most one common edge.
- *Degrees.* Let `D = q_l^2 n°`. All degrees are at most `n° = D/q_l^2`. Fix `(u,z)` in `K° x K°`. The number of the `w` in `K°` such that `(u,w)` and `(z,w)` are `l`-centres has mean `D`, and is independent of the event that `(u,z)` is an `l`-centre. Let `u = (x,y)`. If `(u,w)` and `(u,w')` are in one orbit, then `g_1 = g_2 = 1` for the group element between them, and `w, w'` have the same first coordinate. If `(z,w)` and `(z,w')` are in one orbit, then `g_2 = g_3 = 1`, and `w, w'` have the same second coordinate. So the events for `w` and `w'` are independent, unless `w` and `w'` agree in one coordinate. This happens for at most `2|T°|n°` pairs `(w,w')`. So the variance of the number is at most `2|T°|n° = 2n°^2/|T°|`. By Chebyshev's inequality it differs from `D` by more than `bD` with a probability that tends to 0 as `|T|` grows, for every `b > 0`. The same argument works for the vertices `(u,w)`, where for `z, z'` one has `g_1 = g_2 = 1` or `g_1 = g_3 = 1`, and for `(z,w)`, where for `u, u'` one has `g_2 = g_3 = 1` or `g_1 = g_3 = 1`; in each case one coordinate is the same.
- *Number of vertices.* The number of `l`-centres in `K° x K°` of each of the three kinds has mean `q_l n°^2`. An orbit has at most `|T|^3` points in `K x K`, since each `g_i` is determined by one coordinate of the image, which is in `T`. So the variance is at most `n°^2 |T|^3`, and `n°^2 = |T°|^4`. So the number is `(1 + o(1)) q_l n°^2` with probability near 1.

So for large `|T|` there is a choice of the tilings for which, for each `l`, all but a very small part of the vertices of `H_l` have degree near `D`. By the matching theorem there is a matching `M_l` in `H_l` that covers all but a small part of the vertices. So `|M_l| >= (1 - o(1)) q_l n°^2`, since every edge has one vertex of each kind.

*The square.* Let `P` be the set of all `sp` with `p` in `M_l`, `s` in `S_l`, `l = 1, ..., m`. This is a subset of `K^3`. *Two different triples of `P` have no common pair:* let `(u,z)` be the first pair of `sp`, `p` in `M_l`. It lies in exactly one tile of the pairs (row, column); this tile belongs to the centre which is the first pair of `p`, and `s` is determined since the action is free. As `M_l` is a matching, `p` is determined by its first pair. The same holds for the other two kinds of pairs. So `P` is a partial Latin square, all triples `sp` are different, and by (2)

`|P| = sum_l |S_l||M_l| >= (1 - o(1)) n°^2 >= (1 - h)n^2`.

If `g` is in `E`, then `g(sp) = (gs)p` is in `P` unless `gs` is not in `S_l`. This happens for at most `h|S_l|` elements `s` for each `p`, so for at most `h|P|` triples. QED

## Step 3. The square

Let `F` and `e` be given. Let `E` consist of all `(a,1,1)`, `(1,a,1)`, `(1,1,a^(-1))` with `a` in `F`. Let `h > 0` be small. Lemma 1 gives a `g` for this `h`. Take `K = T x T` and `P` from Lemma 2, with an error at most `g` and at most `h`, and then `K'` and `B` from Lemma 1. So most pairs `(u,z)` in `K' x K'` have the property that `(u,z,B(u,z))` is in `P ∩ B`; "most" and "nearly all" mean all but a share that is as small as we like if `h` is small and `T` is large and invariant. For `g` in `E` and nearly all `p` in `P ∩ B` also `gp` is in `P ∩ B`, because `gp` is in `P` for nearly all, `p -> gp` is injective, and `P \ B` is small. In coordinates, for nearly all `(u,z)` in `K' x K'` and all `a` in `F`

(3) `B(s(a)u, z) = s(a)B(u,z)`, `B(u, t(a)z) = t(a)B(u,z)`, `B(t(a)u, z) = B(u, s(a)z)`.

The first is `g = (a,1,1)`, the second is `g = (1,1,a^(-1))`. For the third take `p = (u',z,w)` and `g = (1,a,1)`: `gp = (t(a)^(-1)u', s(a)z, w)`, so `B(u',z) = w = B(t(a)^(-1)u', s(a)z)`, and put `u' = t(a)u`. All elements that occur here are in `K`.

*Permutations.* The maps `s(a)`, `a` in `F`, are injective partial maps of `K'`: `s(a)` is defined at the `(x,y)` in `K` with `ax` in `T`. They are defined at nearly all points, different ones have different values wherever both are defined, and `s(1)` is the identity. By the argument in the lemma of [B], Part 2, there are permutations `L_a` of `K'`, `a` in `F`, with `L_1 = 1`, `L_a(x) != L_b(x)` for all `x` and all `a != b`, such that `L_a` agrees with `s(a)` at nearly all points. (There a map with some values dropped is completed by Hall's theorem; here values are missing from the start.) In the same way there are permutations `R_a` of `K'` for the maps `t(a)`.

*Blocks.* Let `r >= 2`. We use (2) of [B] with the set `K'` and blocks from `Z_r`: `A_00` is a corner with unit that contains the table of `F`; row `a` of `A_0j`, `j != 0`, is `L_a` for `a` in `F`; column `c` of `A_i0`, `i != 0`, is `R_c` for `c` in `F`; and `A_ij = B` for `i, j != 0`. As in [B] this is a Latin square with unit that contains the table of `F`. The letters of `F` lie in block 0. We go through the places. The blocks of the free letters are assumed to be different from 0, and also the sum of two free blocks; this leaves out a share of at most `3/r`.

- `FF.`: `(a*b)*c` and `a*(b*c)` have the first coordinates `L_(ab)(z)` and `L_a L_b(z)`. For nearly all `z` both are `s(ab)z`.
- `.FF`: the first coordinates are `R_c R_b(u)` and `R_(bc)(u)`. For nearly all `u` both are `t(bc)u`.
- `F.F`: `R_c L_a(z)` and `L_a R_c(z)`, for nearly all `z` both are `s(a)t(c)z`.
- `FFF`: no failure.
- `F..`: for `b = (u,j)`, `c = (z,k)` the first coordinates are `B(L_a(u), z)` and `L_a(B(u,z))`. For nearly all `(u,z)`, `L_a(u) = s(a)u` and `L_a(B(u,z)) = s(a)B(u,z)`; for the second note that `B(u,z)` runs through all of `K'` for fixed `u`. So by (3) both are the same.
- `..F`: for `a = (u,i)`, `b = (z,j)` they are `R_c(B(u,z))` and `B(u, R_c(z))`. The same for nearly all `(u,z)` by (3).
- `.F.`: for `a = (u,i)`, `c = (z,k)` they are `B(R_b(u), z)` and `B(u, L_b(z))`. The same for nearly all `(u,z)` by (3).

For small `h` and large `T` and `r` all shares are at most `e`. This proves part 1. For groups all of whose finite pieces are contained in amenable groups apply this to the amenable group that contains `F` and the products in question.

## Parts 2 and 3

**Part 2.** Suppose that for every `F` some Latin square contains the table of `F`, the places `F..` and `FF.` fail at most with share `1/100`, and `...` at most with share `1/25600`. By part 3 of `bracket-rule-costs-only-at-two-neighbouring-letters`, `G` is LEF.

**Part 3.** If `G` is LEF, finite groups contain the table of `F`, and nothing fails. For amenable `G` see part 1. The property implies sofic by part 2 of the same claim, and some sofic group does not have it by part 5. There are amenable groups that are not LEF: a finitely presented LEF group is residually finite (Vershik and Gordon), and H. Abels constructed a finitely presented solvable group whose quotient by a central subgroup is finitely presented and not residually finite (*An example of a finitely presented solvable group*, 1979; see `abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center`). So the property is strictly weaker than LEF. QED
