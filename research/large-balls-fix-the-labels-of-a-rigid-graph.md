---
rg: 2
id: large-balls-fix-the-labels-of-a-rigid-graph
kind: route
title: Local isomorphisms from the rigid graph to a finite picture form a finite set on which the automorphism group almost acts, almost freely
target: rigid-cayley-graph-is-approximable-iff-group-is-sofic
requires: []
---
Notation of the target. `Γ = Aut(X)`, `o` is a vertex of `X`, `K` is its stabilizer, a finite group. `B(x,r)` is the subgraph induced on the vertices at distance at most `r` from `x`. A *rooted* isomorphism of balls maps centre to centre.

## 1. Large balls are rigid

Since `K` is finite, there is a `ρ >= 1` such that an element of `K` that fixes `B(o,ρ)` pointwise is trivial.

**Lemma.** For every `s >= ρ` there is an `R(s) >= s` such that for each `r >= R(s)` and each rooted automorphism `α` of `B(o,r)` there is exactly one `k` in `K` with `α = k` on `B(o,s)`.

*Proof.* Only one `k` is possible, by the choice of `ρ`. Suppose that for infinitely many `r` there is a rooted automorphism `α_r` of `B(o,r)` whose restriction to `B(o,s)` is not the restriction of an element of `K`. Balls are finite, so a diagonal sequence of the `α_r` converges on every ball. The limit is an automorphism of `X` that fixes `o`, so it is in `K`, and on `B(o,s)` it agrees with some `α_r`. This is a contradiction. QED

We may choose `R` to be nondecreasing.

## 2. The finite sets

Let `W` be a finite subset of `Γ` with `1` in `W`. Let `D` be the maximum of `d(o, γ o)` for `γ` in `W ∪ WW`. Put `s = ρ` and

`R' = R(s + D) + D`.

Let `Y` be a finite graph with degrees at most `Δ`, the degree of `X`. (If `Y_n` converges to `X`, we may remove all edges at vertices of larger degree. A vertex `v` whose ball of radius `r+1` was right has no vertex of larger degree in its ball of radius `r`, and no edge between vertices of this ball is removed. So convergence is not disturbed.) Call a vertex `y` of `Y` *good* if there is a rooted isomorphism `ψ : B(o,R') -> B(y,R')`. Let `Z` be the set of pairs `(y,φ)`, where `y` is good and `φ : B(o,s) -> Y` is the restriction of such a `ψ`; we say that `ψ` *extends* `φ`.

(a) *Over each good `y` there are exactly `|K|` pairs.* Fix `ψ`. All rooted isomorphisms are `ψ α` with a rooted automorphism `α` of `B(o,R')`. On `B(o,s)` they are `ψ k` with `k` in `K` by the Lemma. All `k` occur, and different `k` give different maps on `B(o,s)` since `s = ρ`.

(b) *`φ` determines `ψ` on `B(o, s+D)`.* If `ψ` and `ψ'` extend `φ`, then `α = ψ^-1 ψ'` is a rooted automorphism of `B(o,R')` that is trivial on `B(o,s)`. Since `R' >= R(s+D)`, it agrees on `B(o,s+D)` with some `k` in `K`; this `k` is trivial on `B(o,ρ)`, so `k = 1`.

**The partial action.** Let `z = (y,φ)` be in `Z`, `γ` in `Γ` with `d(o,γ o) <= D`, and let `ψ` extend `φ`. Put

`y' = ψ(γ o)`, `φ' = ψ γ` on `B(o,s)`.

Since `γ B(o,s) = B(γ o, s)` is contained in `B(o,s+D)`, both are defined, and by (b) they do not depend on `ψ`. If `y'` is good, put `z.γ = (y',φ')`; otherwise `z.γ` is not defined.

(c) *`z.γ` is in `Z`, and each extension `ψ''` of `φ'` agrees with `ψ γ` on `B(o,s+D)`.* The map `ψ γ` is a rooted isomorphism from `B(o,R'-D)` to `B(y',R'-D)`: the ball `B(γ o, R'-D)` is contained in `B(o,R')`, a path of length at most `R'-D` that starts at `γ o` stays in `B(o,R')`, a path of length at most `R'-D` in `Y` that starts at `y'` stays in `B(y,R')`, and `ψ` is an isomorphism of induced subgraphs. As `y'` is good, there is a rooted isomorphism `ψ_1 : B(o,R') -> B(y',R')`. The map `ψ_1^-1 ψ γ` is a rooted automorphism of `B(o,R'-D)`, and `R'-D = R(s+D)`. So on `B(o,s+D)` it is equal to some `k` in `K`. Then `ψ'' = ψ_1 k` is a rooted isomorphism from `B(o,R')` to `B(y',R')` that agrees with `ψ γ` on `B(o,s+D)`. So `φ'` is the restriction of `ψ''`, and `z.γ` is in `Z`. By (b) every other extension of `φ'` agrees with `ψ''` on `B(o,s+D)`.

(d) *Products.* Let `γ, γ'` be in `W`, and suppose that `z.γ` and `(z.γ).γ'` are defined. Let `ψ''` extend `φ'` as in (c). Then `(z.γ).γ'` is given by `ψ''(γ' o) = ψ(γγ' o)` and by `ψ'' γ' = ψ γγ'` on `B(o,s)`, because `γ' B(o,s)` is contained in `B(o,s+D)`. As `d(o,γγ' o) <= D`, this says that `z.(γγ')` is defined and equal to `(z.γ).γ'`.

(e) *Free.* If `z.γ = z`, then `ψ γ = ψ` on `B(o,s)`, so `γ` is trivial on `B(o,s)`, hence in `K`, hence `γ = 1`.

(f) *Injective.* Let `z_i = (y_i,φ_i)`, `i = 1, 2`, with `z_1.γ = z_2.γ = (y',φ')`, where `d(o,γ o) <= D`. By (c) an extension `ψ''` of `φ'` agrees on `B(o,s+D)` with `ψ_1 γ` and with `ψ_2 γ`, where `ψ_i` extends `φ_i`. The set `γ^-1 B(o,s) = B(γ^-1 o, s)` is contained in `B(o,s+D)`. So `ψ_1 = ψ_2` on `B(o,s)`, that is, `z_1 = z_2`.

## 3. Part 1

Let `Y_n` be finite graphs that converge to `X`. Fix `W` and form `Z_n` from `Y_n`. Let `b_n` be the number of vertices of `Y_n` that are not good; `b_n/|Y_n|` tends to 0. By (a) `|Z_n| = |K| (|Y_n| - b_n)`. For `γ` in `W ∪ WW` the element `z.γ` is not defined only if `y'` is not good. Here `y'` is at distance at most `D` from `y`, so this happens for at most `(1+Δ)^D b_n` vertices `y` and at most `|K| (1+Δ)^D b_n` elements `z`. So `z -> z.γ` is an injective map (f) from a subset of `Z_n` of proportion tending to 1 into `Z_n`. Complete it to a permutation `τ_n(γ)` of `Z_n`. By (d) `τ_n(γγ') = τ_n(γ') τ_n(γ)` (first `γ`, then `γ'`) except for a proportion of points that tends to 0, for all `γ, γ'` in `W`, and by (e) each `γ` in `W` other than 1 has a proportion of fixed points that tends to 0. So `γ -> τ_n(γ)^-1` is a sofic approximation on `W`. As `W` was arbitrary, `Γ` is sofic; here `Γ` is countable, since `Γ/K` is the vertex set of `X`. If `X` is a Cayley graph of `G`, then `G` acts faithfully on `X` by left translations, so `G` is a subgroup of `Γ`, and subgroups of sofic groups are sofic. QED

## 4. Parts 2 and 3

*Part 2.* One direction is part 1. Conversely let `G` be sofic and `X = Cay(G,S)`. A sofic approximation gives finite sets with permutations `σ_n(s)`, `s` in `S`, such that at almost all points the ball of radius `r` of the labelled graph is the ball of radius `r` in the labelled Cayley graph. Forget the labels and directions, and remove loops and double edges. At almost all points the ball of radius `r` is now the one in `X`. So `X` is a limit of finite graphs. (This direction does not need that `Aut(X)` is discrete.)

*Part 3.* If `G` is sofic, the last paragraph applies to all its Cayley graphs of finite degree. If `G` is not sofic, take a Cayley graph `X` of finite degree with countable automorphism group (Leemann and de la Salle, arXiv:2010.06020, Corollary 1.3). As they explain there, vertex stabilizers are compact, so they are finite or uncountable; here they are finite, and `Aut(X)` is discrete. By part 1 `X` is not a limit of finite graphs. A Cayley graph is vertex-transitive and unimodular. QED

## 5. Part 4

Now `Γ = Aut(X)` is a locally compact group, `K` is compact and open, and `C` is a compact open normal subgroup. Let `U_s` be the pointwise stabilizer of `B(o,s)`. The compact groups `U_s` decrease to 1 and `C` is open, so `U_s` is contained in `C` for some `s`, which we fix. The Lemma holds for every `s` with the same proof, except that `k` is unique only up to `U_s`.

Let `W` be a finite subset of `Γ` with `1` in `W`. The set `C W C ∪ C W W C` is compact; let `D` be the maximum of `d(o,γ o)` over it, and `R' = R(s+D) + D`. Define good vertices, `Z` and extensions as in Section 2. Instead of (b) we have:

(b') *If `ψ` and `ψ'` extend `φ`, then `ψ' = ψ u` on `B(o,s+D)` with some `u` in `U_s`.* Indeed `ψ^-1 ψ'` agrees on `B(o,s+D)` with some `k` in `K`, and `k` is trivial on `B(o,s)`.

As in (c): if `ψ` extends `φ`, `d(o,γ o) <= D` and `ψ(γ o)` is good, then `(ψ(γ o), ψγ)` is in `Z`, and each extension of it agrees with `ψ γ u` on `B(o,s+D)` for some `u` in `U_s`.

*Classes.* Let `Z°` be the set of `(y,φ)` in `Z` such that all vertices at distance at most `3D` from `y` are good. For `z = (y,φ)` in `Z°` let `[z]` be the set of all `(ψ(c o), ψ c)`, `c` in `C`. By (b') and `U_s ⊂ C` it does not depend on the choice of `ψ`. If `z' = (ψ(c o), ψ c)`, then an extension `ψ'` of `z'` is `ψ c u` on `B(o,s+D)`, so the elements `(ψ'(c' o), ψ' c')` are the elements `(ψ(cuc' o), ψ cuc')`; as `c'` runs through `C`, so does `cuc'`. So `[z'] = [z]`, where `[z']` is defined by the same formula. The classes are therefore disjoint or equal. Since `ψ c = ψ c'` on `B(o,s)` exactly if `c^-1 c'` is in `U_s`, each class has exactly `[C:U_s]` elements, a finite number that does not depend on `z`.

*Action.* Let `P` be the set of the classes `[z]`, `z` in `Z°`. For `γ` in `W ∪ WW` put `[z].γ = [(ψ(γ o), ψγ)]`, if this is in `P`. It is well defined: for `z' = (ψ(c o), ψ c)` with the extension `ψ' = ψ c u` we get `ψ' γ = ψ γ (γ^-1 c u γ)` on `B(o,s)`, and `γ^-1 c u γ` is in `C`. In the same way `([z].γ).γ' = [z].(γγ')` for `γ, γ'` in `W`, when both sides are defined. If `[z].γ = [z]`, then `ψ γ = ψ c` on `B(o,s)` for some `c` in `C`, so `c^-1 γ` is in `U_s`, and `γ` is in `C`. If `[z_1].γ = [z_2].γ`, then `ψ_2 γ = ψ_1 γ c` on `B(o,s)` for some `c` in `C`. Both sides define the same element of `Z`. By the statement after (b'), applied to `ψ_2` and `γ` and to `ψ_1` and `γ c`, each extension of this element agrees on `B(o,s+D)` with `ψ_2 γ u` and with `ψ_1 γ c u'`, where `u, u'` are in `U_s`. So after a change of `c` we have `ψ_2 γ = ψ_1 γ c` on `B(o,s+D)`; since `γ^-1 B(o,s)` is contained in `B(o,s+D)`, `ψ_2 = ψ_1 γ c γ^-1` on `B(o,s)`, and `[z_1] = [z_2]`.

*Counting.* If `b_n` vertices of `Y_n` are not good, then at most a constant times `b_n` elements of `Z` are not in `Z°`, and for at most a constant times `b_n` classes `[z].γ` is not in `P`; the constants depend on `Δ`, `D` and `s`. Since all classes have the same size, the proportions tend to 0 in `P` too. As in Section 3 we obtain a sofic approximation of `Γ/C` on the image of `W`. (If `γ` and `γ_1` in `W ∪ WW` have the same image, then `[z].γ = [z].γ_1`, by the computation above.) So `Γ/C` is sofic.

If `G` has the Cayley graph `X`, then `G` is a discrete subgroup of `Γ`, so `G ∩ C` is a finite normal subgroup of `G`. If it is trivial, `G` embeds in `Γ/C`. QED
