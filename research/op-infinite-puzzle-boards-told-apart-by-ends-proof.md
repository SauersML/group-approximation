---
rg: 2
id: op-infinite-puzzle-boards-told-apart-by-ends-proof
kind: route
title: Match the vertices of two boards along their ends, and find the ends again as the almost fixed sets of the group
target: op-infinite-puzzle-boards-told-apart-by-ends
requires: [op-infinite-sliding-puzzles-reach-what-ends-allow]
---

Let `Γ` be an ordinary board with vertices `V`, `E = E(Γ)` and `R = R(Γ)`. By op-infinite-sliding-puzzles-reach-what-ends-allow the group `G = G(Γ)` consists of all permutations of `V` that satisfy the condition on ends and the condition on corridors.

**The board with its ends.** Let `K = V ∪ E`. For a finite `S ⊆ V` and a component `C` of `Γ ∖ S` let `Ĉ` be the union of `C` and the set of all ends whose rays have a tail in `C`. The one-point sets `{v}`, `v ∈ V`, and the sets `Ĉ` are a basis of a topology on `K`. With it `K` is compact and metrizable, the points of `V` are isolated, `V` is dense, and all `Ĉ` are open and closed. (This is well known; it uses that `Γ` is connected and that all degrees are finite.) A permutation `π` of `V` satisfies the condition on ends if and only if `π`, extended by the identity on `E`, is a homeomorphism of `K`. Indeed, if infinitely many `x ∈ C` have `π(x) ∉ C`, then a sequence of them converges to an end in `Ĉ`, but the images stay outside `Ĉ`. For tiles that come into `C`, use `π^{−1}`. The other direction is clear from the basis.

**Tails.** For a bare end `e` a *tail* is a set `T = {r_1, r_2, …}` where `r_0, r_1, r_2, …` is a corridor in `e`. The only accumulation point of `T` in `K` is `e`. Two tails of the same end differ by a finite set. The tail `T` is a whole component of `Γ ∖ {r_0}`, so `T ∪ {e}` is open and `e` is an isolated point of `E`.

## Step 1. Boards with the same ends have the same group

Let `Γ'` be a second ordinary board, with `V'`, `E'`, `R'`, `K'`, and let `h : E → E'` be a homeomorphism with `h(R) = R'`. We construct a bijection `b : V → V'` such that `b ∪ h : K → K'` is a homeomorphism, and such that for every `e ∈ R` there are tails `T` of `e` and `T'` of `h(e)` that `b` maps to each other in their order. Then `π ↦ bπb^{−1}` is an isomorphism from `G(Γ)` to `G(Γ')`, since both conditions are preserved.

Fix metrics on `K` and `K'`. The set `R` is countable; let `R = {e_1, e_2, …}`, finite or infinite. Choose tails `T_i` of `e_i` that are pairwise disjoint, such that all points of `T_i` have distance less than `1/i` from `e_i`. This is possible: a tail of `e_i` meets `T_1, …, T_{i−1}` in finite sets. Choose tails `T'_i` of `h(e_i)` in the same way. Let `V_0 = V ∖ (T_1 ∪ T_2 ∪ …)` and `V'_0 = V' ∖ (T'_1 ∪ T'_2 ∪ …)`.

*Every `e ∈ E ∖ R` is an accumulation point of `V_0`.* Otherwise there is a component `C` of some `Γ ∖ S` with `e ∈ Ĉ` and `C ∩ V_0 = ∅`. A vertex of a tail `T_i = {r_1, r_2, …}` has at most one neighbour outside `T_i`, and only `r_1` has one. So the connected set `C ⊆ T_1 ∪ T_2 ∪ …` meets at most two of the tails, and all ends in `Ĉ` are bare. This is a contradiction.

*First case: `E = R`.* Then `E` is a compact space in which all points are isolated, so it is finite, and `V_0` and `V'_0` are finite. If we make `T_1` or `T'_1` smaller, we get `|V_0| = |V'_0|`. Let `b` map `V_0` to `V'_0` in any way and `T_i` to `T'_i` in order.

*Second case: `E ≠ R`.* The set `E ∖ R` is closed in `E`, because the points of `R` are isolated. An accumulation point of `V_0` in `K` is not in `R`, since a neighbourhood of `e_i` consists of `e_i` and a subset of `V`, all but finitely many of which are in `T_i`. So `V_0 ∪ (E ∖ R)` is compact, and every point of `E ∖ R` is an accumulation point of `V_0`. The same is true for `V'_0`. For `x ∈ V_0` let `a(x)` be a point of `E ∖ R` with the smallest distance to `x`. This distance tends to 0 when `x` runs through `V_0`. Define `a'(y) ∈ E' ∖ R'` for `y ∈ V'_0` in the same way. Let `V_0 = {x_1, x_2, …}` and `V'_0 = {y_1, y_2, …}`. We match the elements of `V_0` and `V'_0` in steps. At step `2k − 1` match `x_k`, if it is not matched yet, with a `y ∈ V'_0` that is not matched yet and has distance less than `1/k` from `h(a(x_k))`. At step `2k` match `y_k`, if it is not matched yet, with an `x ∈ V_0` that is not matched yet and has distance less than `1/k` from `h^{−1}(a'(y_k))`. This gives a bijection `b : V_0 → V'_0`. Let `b` map `T_i` to `T'_i` in order.

*`b ∪ h` is continuous.* Let a sequence of different points `x ∈ V` converge to `e ∈ E`. It is enough to look at sequences of the following three kinds. If all `x` are in one `T_i`, then `e = e_i` and `b(x) → h(e_i)`. If `x ∈ T_i` with `i → ∞`, then `e_i → e`, so `h(e_i) → h(e)`, and `b(x) ∈ T'_i` has distance less than `1/i` from `h(e_i)`. Let all `x` be in `V_0`. If they were matched at odd steps, `a(x) → e`, so `h(a(x)) → h(e)` and `b(x) → h(e)`. If they were matched at even steps, `h^{−1}(a'(b(x))) → e`, so `a'(b(x)) → h(e)`, and `b(x) → h(e)`. A continuous bijection of compact metrizable spaces is a homeomorphism.

## Step 2. The group knows its board

Let `Γ`, `Γ'` be ordinary boards and `Φ : G → G' = G(Γ')` an isomorphism. `G` contains the group `Alt_f(V)` of all even permutations that move finitely many points. By classical theorems (J. D. Dixon and B. Mortimer, *Permutation Groups*, Sections 8.1 and 8.2; `V` and `V'` are both countably infinite, so a theorem on automorphisms is enough) `Alt_f(V)` is simple and contained in every nontrivial normal subgroup of `G`, and every isomorphism `Alt_f(V) → Alt_f(V')` is of the form `g ↦ bgb^{−1}` with a bijection `b : V → V'`. So `Φ(Alt_f(V)) = Alt_f(V')`, and there is such a `b` for the restriction of `Φ`. For `g ∈ G` the permutations `Φ(g)` and `bgb^{−1}` act on `Alt_f(V')` by conjugation in the same way. The centralizer of `Alt_f(V')` in the group of all permutations of `V'` is trivial. So `Φ(g) = bgb^{−1}` for all `g ∈ G`.

**Almost fixed sets.** Call `A ⊆ V` *almost fixed* if `gA` and `A` differ by a finite set for every `g ∈ G`. (Such sets are called `G`-commensurated in the literature, and the Stone dual of their algebra modulo finite sets is the space of ends of the `G`-set `V`; see Y. Cornulier, *Near actions*, arXiv:1901.05065.) *`A` is almost fixed if and only if `A = U ∩ V` for an open and closed `U ⊆ K`.*

Let `U` be open and closed, `g ∈ G`, and suppose that infinitely many `x ∈ U ∩ V` have `g(x) ∉ U`. A sequence of them converges to an end `e ∈ U`, and `g(x) → e` too. This is a contradiction, as `U` is open. The same holds for `g^{−1}`.

Conversely, let `A` be not of this form. Then the closures of `A` and of `V ∖ A` have a common point, and this is an end `e`.

- *`e` is not bare.* Choose different points `a_1, b_1, a_2, b_2, …` with `a_k ∈ A`, `b_k ∈ V ∖ A` that converge to `e`. Let `g` exchange `a_k` and `b_k` for all `k`. Extended by the identity on `E` it is a homeomorphism of `K`. A tail of a bare end contains only finitely many of these points, since they converge to `e`. So `g ∈ G`. And `gA ∖ A` contains all `b_k`, so `A` is not almost fixed.
- *`e` is bare.* As `Γ` is ordinary, there is a second end. Let `r_0, r_1, …` be a corridor in `e`. The shift along a double ray that comes in from `e` and goes to the second end is in `G`, and it maps `r_i` to `r_{i−1}` for all large `i`. There are infinitely many `r_i` in `A` and infinitely many in `V ∖ A`. So there are infinitely many `i` with `r_i ∈ A` and `r_{i−1} ∉ A`, and `A` is not almost fixed.

**The ends.** If `U` and `U'` are open and closed in `K` and `U ∩ V` and `U' ∩ V` differ by a finite set, then `U ∩ E = U' ∩ E`, and conversely. Every open and closed subset of `E` is of the form `U ∩ E`. So the Boolean algebra of almost fixed sets modulo finite sets is isomorphic to the algebra of open and closed subsets of `E`. The bijection `b` maps almost fixed sets for `G` to almost fixed sets for `G'`. By Stone duality it induces a homeomorphism `h : E → E'`.

**The bare ends.** Let `e` be an isolated point of `E`, and let `A` be an almost fixed set that belongs to `{e}`. *Then `e` is bare if and only if every `g ∈ G` that is the identity outside `A` moves only finitely many points.* We show this for every `A` that belongs to `{e}`. The property on the right is preserved by `b`. So `h(R) = R'`, and Step 2 is complete.

- If `e` is not bare, exchange infinitely many disjoint pairs of points of `A`. All points of `A` converge to `e`, and a tail of another end contains only finitely many points of `A`. So this permutation is in `G`.
- If `e` is bare, `A` consists of a tail and finitely many other points, up to a finite set. Let `g ∈ G` be the identity outside `A`. Then `gA = A`, and `g` is a translation `r_i ↦ r_{i+m}` for all large `i`. As `gA = A`, we have `m = 0`.

This proves part 1.

## Step 3. Which pairs occur

We have seen that `E` is compact, metrizable and totally disconnected, and that bare ends are isolated. `E` is not empty, because an infinite connected graph with finite degrees contains a ray. The pair in which `E = R` is one point does not belong to an ordinary board.

Let `(E, R)` be another such pair. We may take `E` as a closed subset of the Cantor set `{0,1}^N`. Let `Γ_0` be the tree whose vertices are the finite initial parts of the sequences in `E`, where each word is connected with the words that are one letter longer. Its space of ends is `E`. If `e ∈ E` is isolated, then all long initial parts of `e` have degree 2, so `e` is bare. If `e` is not isolated, it is not bare. Now take all words that are an initial part of at least one isolated `e ∉ R`, and attach one new vertex to each of these words (only one, also if the word belongs to several such `e`). All degrees stay at most 4. This does not change the space of ends, and exactly the ends in `R` are bare. (An end `e' ∈ R` has only finitely many initial parts in common with other points of `E`, as it is isolated.) If the resulting board is a line, then `E = R` has two points; attach one more vertex to one vertex of the line. So we get an ordinary board with the pair `(E, R)`.

This proves part 2. For part 3, the group of an ordinary board contains `Alt_f(V)`, so it is neither finite nor abelian. ∎
