---
rg: 2
id: acylindrically-hyperbolic-groups-are-f-sigma-proof
kind: route
title: "Record an action by its displacement function, which lives in a compact space; read the cusped space off finite balls; kill powers to get torsion limits"
target: acylindrically-hyperbolic-groups-are-f-sigma
requires: []
---
Fix `n ≥ 1`, let `F` be free on `x_1, ..., x_n`, and let `|w|` be the length of `w ∈ F`. A point of `𝒢_n` is a normal subgroup `N` of `F`; the group is `G = F/N`. `𝒢_n` is a closed subset of the compact space `2^F` of all subsets of `F`. In `𝒢` every `𝒢_n` is open and closed, so a subset of `𝒢` is a countable union of closed sets if its part in each `𝒢_n` is one. For a fixed word `w` the set `{N : w ∈ N}` is open and closed. We use this all the time: a condition on `N` that depends only on whether finitely many given words are in `N` defines a set that is open and closed.

**Virtually cyclic groups form an open set `𝒱`.** Finite groups count as virtually cyclic. A virtually cyclic group is finitely presented, so all marked groups near it are quotients of it, and quotients of virtually cyclic groups are virtually cyclic. So `𝒢_n \ 𝒱` is closed. It is therefore enough to find countably many closed sets whose union, up to virtually cyclic groups, is `𝒜𝓗 ∩ 𝒢_n`, and the same for `𝓡𝓗`.

A *hyperbolic space* is a geodesic metric space in which geodesic triangles are thin. A metric space satisfies the *four-point condition* with `δ` if

    d(a,b) + d(c,e) ≤ max(d(a,c) + d(b,e), d(a,e) + d(b,c)) + δ     for all a, b, c, e.

For geodesic spaces the two are equivalent, and each constant is bounded in terms of the other one.

## 1. One scale is enough for WPD

Let `G` act by isometries on a hyperbolic space `X`, let `g ∈ G` and `o ∈ X`, and put `p_i = g^i o`. Suppose that for some `k, D ≥ 1`

    d(o, p_i) ≥ i/k for all i ≥ 1,    d(o, p_1) ≤ D.                    (1)

So `|i-j|/k ≤ d(p_i, p_j) ≤ D|i-j|`, and `g` is loxodromic. Recall that `g` satisfies the *WPD condition* if for every `ε > 0` and `x ∈ X` there is `P ≥ 1` such that only finitely many `h ∈ G` have `d(x, hx) < ε` and `d(g^P x, h g^P x) < ε`.

**Lemma 1.** There is a number `κ_1`, depending only on `k`, `D` and the constant `δ` of `X`, such that the following holds. Suppose that for some `L ≥ 1` the set

    E = {h ∈ G : d(o, ho) ≤ κ_1, d(p_L, h p_L) ≤ κ_1}

is finite. Then `g` satisfies the WPD condition.

*Proof.* Let triangles in `X` be `δ`-thin: each side lies in the `δ`-neighbourhood of the other two. By the stability of quasi-geodesics there is `A = A(δ, k, D)` such that for `a ≤ c` the points `p_b` with `a ≤ b ≤ c` have distance at most `A` from every geodesic from `p_a` to `p_c`, and every point of such a geodesic has distance at most `A` from one of these `p_b`. The same holds for the points `h p_i`, for every `h ∈ G`. Put `A_1 = 2A + 2δ` and `κ_1 = 2A_1`.

Let `ε > 0`. Choose `i` with `i/k > A + 2δ + ε` and put `P = 2i + L`. Let `H` be the set of all `h ∈ G` with `d(o, ho) ≤ ε` and `d(p_P, h p_P) ≤ ε`. We show that `H` is finite.

*The middle of the translated path is near the path.* Let `h ∈ H`, and let `q` be `i` or `i + L`. There is a point `x` on a geodesic from `h p_0` to `h p_P` with `d(h p_q, x) ≤ A`. In the quadrilateral `p_0, p_P, h p_P, h p_0` the point `x` has distance at most `2δ` from one of the other three sides. The points of the sides `[p_0, h p_0]` and `[p_P, h p_P]` have distance at most `ε` from `h p_0` or from `h p_P`. But `d(x, h p_0) ≥ q/k - A > 2δ + ε` and `d(x, h p_P) ≥ (P - q)/k - A > 2δ + ε`. So `x` has distance at most `2δ` from a point of `[p_0, p_P]`, and this point has distance at most `A` from some `p_{q'}` with `0 ≤ q' ≤ P`. Hence `d(h p_q, p_{q'}) ≤ A_1`. Let `j(h)` be this number `q'` for `q = i`, and `j'(h)` the one for `q = i + L`.

*Counting.* Let `h, h_0 ∈ H` with `j(h) = j(h_0)` and `j'(h) = j'(h_0)`. Then `h p_i` and `h_0 p_i` are both within `A_1` of the same point, and so are `h p_{i+L}` and `h_0 p_{i+L}`. So `h_0^{-1}h` moves `p_i = g^i o` and `p_{i+L} = g^i p_L` by at most `2A_1 = κ_1`. That is, `g^{-i} h_0^{-1} h g^i ∈ E`. So for given `h_0` there are at most `|E|` such `h`. There are at most `(P + 1)^2` pairs `(j(h), j'(h))`. So `|H| ≤ (P + 1)^2 |E|`.

This is the WPD condition at the point `o`, since `i` and `P` depend only on `ε`. For another point `x` apply it with `ε + 2d(o, x)` in place of `ε`. ∎

## 2. Acylindrically hyperbolic groups

By a theorem of Osin (arXiv:1304.1246, Theorem 1.2) a group is acylindrically hyperbolic if and only if it is not virtually cyclic and acts by isometries on a hyperbolic space such that some element is loxodromic and satisfies the WPD condition.

**The closed sets.** Let `p = (g, k, δ, κ, L, M)` with `g ∈ F` and integers `k, δ, κ, L, M ≥ 1`. We ask for `κ > κ_1`, where `κ_1` is the number of Lemma 1 for `k`, for `D = k·|g|` (we need only `g ≠ 1`), and for the thin-triangle constant of geodesic spaces that satisfy the four-point condition with `δ`. Let `Z_p` be the set of all pairs `(N, ℓ)`, where `N ∈ 𝒢_n` and `ℓ: F -> ℝ` is a function with

1. `0 ≤ ℓ(u) ≤ k|u|`, `ℓ(u^{-1}) = ℓ(u)` and `ℓ(uv) ≤ ℓ(u) + ℓ(v)` for all `u, v ∈ F`;
2. for every `u ∈ F`: `u ∉ N` or `ℓ(u) = 0`;
3. `d(u, v) = ℓ(u^{-1}v)` satisfies the four-point condition with `δ` on `F`;
4. `ℓ(g^i) ≥ i/k` for all `i ≥ 1`;
5. for all `h_0, ..., h_M ∈ F`: there are `a < b` with `h_a^{-1}h_b ∈ N`, or there is `a` with `max(ℓ(h_a), ℓ(g^{-L} h_a g^L)) ≥ κ`.

By 1 the function `ℓ` is a point of the product `∏_{u ∈ F} [0, k|u|]`, which is compact and metrizable. Each of the conditions, for fixed `u, v, i, h_a, ...`, involves the values of `ℓ` at finitely many places, in inequalities that are not strict, and finitely many questions whether a word is in `N`. So each defines a closed set of pairs, and `Z_p` is closed. Its projection `C_p` to `𝒢_n` is closed, since the second factor is compact.

**Every group in `C_p` is acylindrically hyperbolic or virtually cyclic.** Let `(N, ℓ) ∈ Z_p` and `G = F/N`. By 1 and 2 `ℓ(uz) = ℓ(u)` for `z ∈ N`: indeed `ℓ(uz) ≤ ℓ(u) + 0`, and `ℓ(u) = ℓ(uz·z^{-1}) ≤ ℓ(uz)`. So `d` is a pseudometric on `G`, invariant under multiplication from the left. Identify points of distance 0. We obtain a metric space `Y` with an action of `G` by isometries, and `Y` satisfies the four-point condition with `δ`. Its injective hull `E(Y)` is a geodesic metric space that contains `Y` and satisfies the four-point condition with the same `δ` (Lang, arXiv:1107.5971, Propositions 1.3 and 3.8). A point of `E(Y)` is a function on `Y`, and an isometry `s` of `Y` acts on `E(Y)` by `f -> f∘s^{-1}`; this extends the action of `G` on `Y` (Proposition 3.7 there). So `G` acts on the hyperbolic space `X = E(Y)`. Let `o ∈ Y` be the image of `1`. Then `d(o, uo) = ℓ(u)`. By 4 and by `ℓ(g) ≤ k|g|`, (1) holds with `D = k|g|`. By 5 at most `M` elements `h` of `G` have `ℓ(h) < κ` and `ℓ(g^{-L} h g^L) < κ`, that is, `d(o, ho) < κ` and `d(p_L, h p_L) < κ`. As `κ > κ_1`, the set `E` of Lemma 1 is finite. So `g` is loxodromic and satisfies the WPD condition, and Osin's theorem applies.

**Every acylindrically hyperbolic group is in some `C_p`.** Let `G = F/N` act on a hyperbolic space `X` with a loxodromic element that satisfies the WPD condition. Let `g ∈ F` be a word for this element, `o ∈ X`, and `ℓ(u) = d(o, uo)`. Let `τ > 0` be the translation length `lim ℓ(g^i)/i`. Since `ℓ(g^{i+j}) ≤ ℓ(g^i) + ℓ(g^j)`, we have `ℓ(g^i) ≥ τi` for all `i`. Let `k` be an integer with `k ≥ ℓ(x_a)` for all generators and `k ≥ 1/τ`. Then 1, 2 and 4 hold, and 3 holds for some integer `δ`. Choose an integer `κ > κ_1`. By the WPD condition for `x = o` and `ε = κ` there is `L` such that only finitely many elements `h` of `G` have `d(o, ho) < κ` and `d(p_L, h p_L) < κ`. Let `M ≥ 1` be at least their number. Then 5 holds, and `N ∈ C_p`.

(In the same way an infinite virtually cyclic group is in some `C_p`: let it act on its Cayley graph.)

So `𝒜𝓗 ∩ 𝒢_n = ∪_p C_p \ 𝒱`. There are countably many `p`, and `𝒢_n \ 𝒱` is closed. So this is a countable union of closed sets. The uniform version in the claim is what we have shown about `C_p`.

## 3. Relatively hyperbolic groups

We use the following facts about a finitely generated group `G`.

- If `G` is hyperbolic relative to `{P_1, ..., P_m}`, then all `P_i` are finitely generated (Dahmani, Guirardel and Osin; see arXiv:2004.07479, Proposition 4.12 and Definition 4.13). Finite groups can be removed from the collection (see the proof of Theorem 3.34 in arXiv:math/0601311).
- (Groves and Manning, arXiv:math/0601311, Theorem 3.25.) Let `P_1, ..., P_m` be finitely generated and let `S` be a finite generating set of `G` such that `P_i ∩ S` generates `P_i`. Then `G` is hyperbolic relative to `{P_1, ..., P_m}` if and only if the cusped space `X(G, {P_i}, S)` is hyperbolic. For `m = 0` this is the Cayley graph. (In that theorem a finite relative presentation is given from the start. If `G` is relatively hyperbolic, there is one. For the other direction, their step from (5) to (1), it is not needed: the cusped space satisfies Gromov's definition (Definition 2.38 there), which for finitely generated groups is equivalent to the one used by Osin; see the remark before Definition 4.13 in arXiv:2004.07479.)

**The closed sets.** Let `q = (T_1, ..., T_m, y_1, ..., y_m, δ)` with `m ≥ 0`, finite subsets `T_i = T_i^{-1}` of `F`, letters `y_i ∈ {x_1, ..., x_n}`, and an integer `δ ≥ 1`. For `N ∈ 𝒢_n` let `G = F/N`, let `P_i` be the subgroup of `G` generated by the image of `T_i`, and let `S` be the image of `{x_1^{±1}, ..., x_n^{±1}} ∪ T_1 ∪ ... ∪ T_m`. Let `X_q(N)` be the following graph. Its vertices are the elements of `G` (depth 0) and the triples `(i, a, r)` with `1 ≤ i ≤ m`, `a ∈ G` and depth `r ≥ 1`; we also write `(i, a, 0)` for `a`. Its edges join

- `a` and `as`, for `a ∈ G`, `s ∈ S`;
- `(i, a, r)` and `(i, a, r+1)`, for `r ≥ 0`;
- `(i, a, r)` and `(i, ab, r)`, for `r ≥ 1`, where `b` is a product of at most `2^r` elements of `T_i`.

Let `D_q` be the set of all `N` such that `y_i ∉ P_i` in `G` for all `i`, and the vertices of `X_q(N)` satisfy the four-point condition with `δ`.

**`D_q` is closed.** The first condition says that `y_i^{-1}u ∉ N` for every product `u` of elements of `T_i`. This is an intersection of closed sets. For the second one take four vertices, given by words in `F`, indices and depths. The distance of two of them is bounded by a number that does not depend on `N`: go up to depth 0, then along the word, then down. Whether it is at most `r` depends only on finitely many questions whether a word is in `N`. For there are finitely many ways to write down a path with at most `r` edges from the first vertex: each edge is given by its kind and by an element of the finite set `{x_1^{±1}, ..., x_n^{±1}} ∪ T_1 ∪ ... ∪ T_m`, or by a product of at most `2^{r'}` elements of `T_i`, where the depth `r'` is at most the depth of the first vertex plus `r`; and the path ends at the second vertex if index and depth are right and a certain word is in `N`. So the set of the `N` for which these four vertices satisfy the inequality is open and closed, and the intersection over all quadruples is closed.

**`D_q` and `𝓡𝓗`.** The graph `X_q(N)` is the cusped space of Groves and Manning for `S`, with one difference: there the horizontal edges in the horoballs are defined with the word metric of `P_i` for the generating set `P_i ∩ S`, which may be larger than the image of `T_i`. The two word metrics differ by a factor of at most `2^c` for some integer `c`. An edge at depth `r` for the larger set can be replaced by a path with at most `2c + 1` edges: go down `c` levels, one step, up `c` levels. So the identity on the vertices is a quasi-isometry of the two graphs, and one is hyperbolic if and only if the other one is.

Let `N ∈ D_q`. Then `X_q(N)` is hyperbolic. If some `P_i` is finite, leave out its horoballs. A path through one of them can be replaced by a path in the coset with a bounded number of edges. So the smaller graph is quasi-isometrically embedded in `X_q(N)`, and it is hyperbolic too. By the theorem of Groves and Manning `G` is hyperbolic relative to those `P_i` that are infinite, and they are proper subgroups. So `G` is in `𝓡𝓗` or virtually cyclic.

Let `N ∈ 𝓡𝓗`. Then `G` is hyperbolic relative to proper, finitely generated, infinite subgroups `P_1, ..., P_m`, `m ≥ 0`. Let `T_i` be a finite symmetric set of words for generators of `P_i`. As `P_i` is proper, it does not contain all generators; let `y_i` be one that is not in `P_i`. By the theorem `X_q(N)` is hyperbolic, so it satisfies the four-point condition for some integer `δ`, and `N ∈ D_q`.

So `𝓡𝓗 ∩ 𝒢_n = ∪_q D_q \ 𝒱`. This is a countable union of closed sets.

## 4. The sets are not simpler

Let `n ≥ 2`. We use a theorem of Olshanskii (*On residualing homomorphisms and G-subgroups of hyperbolic groups*, 1993, Theorem 3, as quoted by Osin in arXiv:2004.07479, page 22): let `G` be a non-elementary hyperbolic group, `K ⊆ G` finite and `g ∈ G` of infinite order. Then there is `m ≥ 1` such that `G/⟨⟨g^m⟩⟩` is non-elementary hyperbolic and `G -> G/⟨⟨g^m⟩⟩` is injective on `K`.

List the elements of `F` as `w_1, w_2, ...`. For a sequence `x ∈ {0,1}^ℕ` define non-elementary hyperbolic quotients `G_0 = F -> G_1 -> G_2 -> ...`. If `x_r = 0`, let `G_r = G_{r-1}`. If `x_r = 1`, let `w` be the first element of the list that has infinite order in `G_{r-1}` (there is one, since `G_{r-1}` is infinite and hyperbolic), and let `G_r = G_{r-1}/⟨⟨w^m⟩⟩`, with the least `m ≥ 1` such that the quotient is non-elementary hyperbolic and the quotient map is injective on the ball of radius `r`. Let `f(x) ∈ 𝒢_n` be the direct limit.

- `f` is continuous: the maps `G_r -> G_{r+1} -> ...` are injective on the ball of radius `r`, so the first `r` terms of `x` determine the ball of radius `r` in `f(x)`.
- If `x` has only finitely many terms 1, then `f(x)` is one of the `G_r`, so it is in `𝓗 ⊆ 𝓡𝓗 ⊆ 𝒜𝓗`.
- If `x` has infinitely many terms 1, then `f(x)` is a torsion group. For let `w_a` be the first element of the list that has infinite order in `f(x)`. It has infinite order in all `G_r`, and `w_1, ..., w_{a-1}` have finite order in `G_r` for all large `r`. So the next time that a term is 1, a power of `w_a` is killed, a contradiction. A torsion group has no loxodromic elements, so `f(x) ∉ 𝒜𝓗`.

So for each of the three sets the preimage under `f` is the set `Q` of the sequences with finitely many terms 1. It is well known that `Q` is `Σ⁰₂`-complete. So the three sets are `Σ⁰₂`-hard, and by Sections 2 and 3 (and since `𝓗` is countable) they are `Σ⁰₂`-complete. In particular they are not countable intersections of open sets: `Q` is countable and dense in `{0,1}^ℕ`, so by Baire's theorem it is not one.

## 5. The two corollaries

*The nine classes.* To be torsion-free is a closed condition: for all `w ∈ F` and `m ≥ 1`, `w^m ∉ N` or `w ∈ N`. To have no non-trivial finite normal subgroup is a closed condition too: for all finite lists of words `u_1, ..., u_a`, it is not true that at least one `u_b ∉ N` and that the images of the `u_b` form a subgroup of `G` that is normalized by the generators; the condition on one list depends on finitely many words. (If the images of a finite set are mapped into the set by conjugation with each generator, they are permuted by it.) The intersection of a closed set and a countable union of closed sets is a countable union of closed sets.

*Forced by a ball.* Let `S ⊆ 𝒢_n` be closed. `𝒜𝓗 ∩ S` is the union of the countably many closed sets `(C_p \ 𝒱) ∩ S`. If it is not meagre in `S`, one of them contains a non-empty open subset of `S`. For `𝓡𝓗` use the sets `D_q \ 𝒱`. ∎
