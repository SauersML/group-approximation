---
rg: 2
id: torsion-group-with-large-second-bounded-cohomology-pf
kind: route
title: "Proof: on a surface, every disc that kills a large power needs many neighbours, so there are few such discs"
target: torsion-group-with-large-second-bounded-cohomology
requires: []
---

All homology and cohomology has real coefficients. `‖·‖` on `H_2` is the `l^1`-seminorm (Gromov norm).

**The idea.** Kill `t^m` in a hyperbolic group `H`. A surface in the quotient `H_m` is a surface in `H` with `b` holes, and each hole runs `m` times (or more) along `t`. If the edge of a hole runs along another hole, or along itself, the surface can be repaired: the number of holes goes down, and the Euler characteristic does not get worse. After the repairs the edge of every hole meets the rest of the surface in at least `m / const` places, because two different axes of conjugates of `t` stay together only for a bounded time. A surface of Euler characteristic `χ` has room for only `const · |χ|` such places, so at most `(const/m) |χ|` holes are left, and the norm in `H_m` is almost the norm in `H`.

## 1. Lines

Let `H` be a hyperbolic group and `t ∈ H` of infinite order. If `H` is virtually cyclic, then `H_2(H) = 0` and Theorem 1 below says nothing. So let `H` be non-elementary. Let `E = E(t)` be the maximal virtually cyclic subgroup that contains `t`. If `g t^k g^(-1) = t^l` with `k, l ≠ 0`, then `g ∈ E`. The group `E` acts by isometries on the real line, with finite kernel, such that `t` is the translation by 1.

Let `𝒴 = H/E` be the set of left cosets. To `Y = gE` belongs a line `R_Y = gE ×_E R`. The group `H` permutes the lines isometrically, and the stabiliser of `Y` is `E_Y = g E g^(-1)`. Write `t_Y = g t g^(-1)`; it moves `R_Y` by 1. (`t_Y` depends on `g`, but the subgroup `⟨t_Y^m⟩` does not, as soon as `⟨t^m⟩` is normal in `E`.)

**Fact 1.** There are points `p_Y(X) ∈ R_Y` for all `X ≠ Y` in `𝒴`, with `p_(hY)(hX) = h p_Y(X)`, and a number `K` such that

- (L1) if `|p_Y(X) - p_Y(Z)| > K` for distinct `X, Y, Z`, then `p_Z(X) = p_Z(Y)` and `p_X(Z) = p_X(Y)`;
- (L2) for `X ≠ Z` there are only finitely many `Y` with `|p_Y(X) - p_Y(Z)| > K`.

*Source.* The subgroup `E` is hyperbolically embedded in `H` (Dahmani, Guirardel and Osin, [arXiv:1111.7048](https://arxiv.org/abs/1111.7048)): for a finite generating set `A` of `H` the Cayley graph of `H` for `A ⊔ E` is hyperbolic, and the metric `d̂` on `E`, which measures paths that use no edge inside the coset `E` itself, has finite balls. Let `π_Y(X) ⊂ Y` be the set of all end points in `Y` of shortest paths from `X` to `Y` in this graph. Bestvina, Bromberg, Fujiwara and Sisto show ([arXiv:1711.08722](https://arxiv.org/abs/1711.08722), Section 5.1, Lemma 5.2 and Proposition 5.4) that there is a number `θ` such that `π_Y(X)` has `d̂`-diameter at most `θ`, and:

- if the `d̂`-diameter of `π_Y(X) ∪ π_Y(Z)` is larger than `θ`, every shortest path from `X` to `Z` runs through an edge of `Y`, and then the *sets* `π_Z(X)` and `π_Z(Y)` are equal. (Cut a shortest path from `X` to `Z` at `Y`. The part behind `Y` is a shortest path from `Y` to `Z`; and every shortest path from `Y` to `Z` can be put in its place, because all edges inside `Y` have length 1.) By symmetry `π_X(Z) = π_X(Y)`.
- For given `X, Z` this happens for finitely many `Y` only.

Map `Y = gE` to `R_Y` by `gε ↦ [g, ε·0]`, and let `p_Y(X)` be the midpoint of the smallest interval that contains the image of `π_Y(X)`. Since `d̂`-balls are finite, there is a `K` such that `|p_Y(X) - p_Y(Z)| > K` implies that the `d̂`-diameter of `π_Y(X) ∪ π_Y(Z)` is larger than `θ`. ∎

`K` depends on `H` and `t`, not on any power `m`.

**Order.** For `X ≠ Z` let `L(X, Z)` be the finite set of all `Y ≠ X, Z` with `|p_Y(X) - p_Y(Z)| > 2K`. For `Y ≠ Y'` in `L(X, Z)` write `Y < Y'` if `p_(Y')(Y) = p_(Y')(X)` and `p_Y(Y') = p_Y(Z)`.

**Lemma 1.** This is a linear order on `L(X, Z)`.

*Proof.* The point `p_Y(Y')` has distance more than `K` from `p_Y(X)` or from `p_Y(Z)`. In the first case (L1) gives `p_(Y')(Y) = p_(Y')(X)`. This point has distance more than `2K` from `p_(Y')(Z)`, so (L1) gives `p_Y(Z) = p_Y(Y')`. So `Y < Y'`. In the second case `Y' < Y` in the same way. Both together are impossible, because `p_Y(X) ≠ p_Y(Z)`. Let `Y < Y' < Y''`. Then `|p_(Y')(Y) - p_(Y')(Y'')| = |p_(Y')(X) - p_(Y')(Z)| > 2K`, so `p_(Y'')(Y) = p_(Y'')(Y') = p_(Y'')(X)`. This excludes `Y'' < Y`, so `Y < Y''`. ∎

## 2. The filled group

Take `m` such that `⟨t^m⟩` is normal in `E`; this holds for all multiples of some `m_0`. Let `N` be the normal closure of `t^m` in `H`, and `H_m = H/N`.

**Fact 2.** For all large such `m`:

- `H_m` is hyperbolic, and `N ∩ E = ⟨t^m⟩` (Osin; Groves and Manning; Dahmani, Guirardel and Osin, arXiv:1111.7048, Theorem 7.15 in the numbering used by Sun; the Cayley graph of `H_m` for `A` and the finite group `E/⟨t^m⟩` is hyperbolic, so `H_m` is a hyperbolic group);
- there is a transversal `T` of the left cosets of `EN` in `H` such that `N` is the free product of the groups `s ⟨t^m⟩ s^(-1)`, `s ∈ T` (the Cohen-Lyndon property: Sun, [arXiv:1809.08762](https://arxiv.org/abs/1809.08762), Theorem 2.5).

For `h ∈ H` write `h = s ε ν'` with `s ∈ T`, `ε ∈ E`, `ν' ∈ N`. Then `h = ν s ε` with `ν ∈ N`, and

(1) `h t^m h^(-1) = ν s t^(±m) s^(-1) ν^(-1)`, where the sign is the one in `ε t^m ε^(-1) = t^(±m)`.

**Theorem 1.** There is a constant `C`, depending on `H` and `t`, such that for all large `m` as above and all `α ∈ H_2(H)` with image `ᾱ ∈ H_2(H_m)`

`(1 - C/m) ‖α‖ <= ‖ᾱ‖ <= ‖α‖`.

The second inequality is clear. The first is proved in Sections 3 to 7, with `C = 36K`. Both seminorms are continuous on the finite-dimensional space `H_2(H)`, so we may assume that `α` is rational.

## 3. Surfaces with holes

**Surfaces and the norm.** For a rational class `γ` of a group `Q`, `‖γ‖ = inf -2χ(S)/n`, over all maps of closed oriented surfaces `S` to `BQ` with `[S] = nγ`, `n >= 1`, where components with `χ >= 0` are not counted (Calegari, *scl*, Section 1.2.5). For `Q = H_m` components with `χ >= 0` have class zero: `π_2(BQ) = 0`, and an abelian subgroup of a hyperbolic group is virtually cyclic. So we use only surfaces whose components have negative Euler characteristic; the empty surface is allowed.

**Definition.** Let `S → BH_m` be such a surface. A *puncturing* consists of disjoint closed discs `Δ_1, …, Δ_b` in `S` and a map `S' → BH`, `S' = S - ∪ int Δ_i`, such that

- the boundary curve `B_i = ∂Δ_i` maps to a conjugate of `t^(m k_i)` with `k_i ≠ 0`,
- the composition `S' → BH → BH_m` is homotopic to the given map on `S'`.

Puncturings exist. `BH_m` is made from `BH` by gluing one 2-cell along `t^m` and cells of dimension 3 and more. Make the map cellular on `S` and transverse to the centre of that 2-cell; then `k_i = ±1`. If some `k_i` is zero, one can fill the hole in `BH`; so holes with `k_i = 0` never have to be counted.

Since `π_2(BH_m) = 0`, the map on `S` is determined up to homotopy by the map on `S'`.

**Lemma 2.** Let `[S] = nᾱ`, and let `S'` be a puncturing with `b` holes. Then `n ‖α‖ <= 2(-χ(S) + b)`.

*Proof.* We may assume `‖α‖ > 0`. By duality there is `e ∈ H_b^2(H)` with `⟨e, α⟩ = ‖α‖` and `‖e‖_∞ = 1`. Let `η > 0` and let `c` be a bounded cocycle for `e` with `|c| <= 1 + η`. We may take the homogeneous cocycle alternating. Then the inhomogeneous cocycle has `c(h, h^(-1)) = 0` and `c(1, h) = c(h, 1) = 0`. Let `Ĥ = H × R` with the product `(h, u)(h', u') = (hh', u + u' + c(h, h'))`, and `f(h, u) = u`. So `f(x^(-1)) = -f(x)`, and `f(xy)` differs from `f(x) + f(y)` by at most `1 + η`. Let `q(x) = lim f(x^k)/k`. This is a homogeneous quasimorphism on `Ĥ`, constant on conjugacy classes, with `q(xu) = q(x) + u` for `u` in the central subgroup `R`.

*Its defect.* `D(q) <= 2(1 + η)`. For `D(q) = sup |q([x, y])|` (Bavard; *scl*, Lemma 2.24). Let `k` be odd. There are two permutations of `k` points whose commutator is a cycle of length `k`. So the torus with one hole has a connected cover of degree `k` with one boundary curve. Its genus is `(k + 1)/2`, so `[x, y]^k` is a product of `(k + 1)/2` commutators (Culler). A product `P` of `g` commutators is a word of `4g` letters which cancel in pairs, so `|f(P)| <= (4g - 1)(1 + η)`. Take `g = (k + 1)/2`, divide by `k`, and let `k → ∞` through the odd numbers.

*The class on the quotient.* Let `t̂` be the lift of `t` with `q(t̂) = 0`. The lifts of `h t^(mk) h^(-1)` with `q = 0` are unique, namely `ĥ t̂^(mk) ĥ^(-1)`. Let `σ : N → Ĥ` be the homomorphism with `σ(s t^m s^(-1)) = ŝ t̂^m ŝ^(-1)` for `s ∈ T`. By (1) and uniqueness, `σ(h t^m h^(-1)) = ĥ t̂^m ĥ^(-1)` for all `h ∈ H`. (Here `σ(ν)` and any other lift of `ν` give the same conjugate.) So `N̂ = σ(N)` is a normal subgroup of `Ĥ`, it meets `R` only in 0, and `Ĥ/N̂` is a central extension of `H_m` by `R`. Its class `e_m ∈ H^2(H_m)` restricts to `e` on `H`. So `⟨e_m, nᾱ⟩ = n⟨e, α⟩ = n‖α‖`.

*The value on `S`.* Let `S_1` be a component of `S`, `S_1'` its part in `S'`, with holes `γ_1, …, γ_p` as elements of `π_1(S_1')`. If `p >= 1`, the group `π_1(S_1')` is free, so `π_1(S_1') → H` lifts to a homomorphism `ρ̂` to `Ĥ`. The element `ρ̂(γ_i)` is an element of `N̂` times the central element `q(ρ̂(γ_i))`. From `∏[x_j, y_j] ∏γ_i = 1` we get in `Ĥ/N̂` that `∏[x̂_j, ŷ_j]` is the central element `r = -Σ_i q(ρ̂(γ_i))`. So `⟨e_m, [S_1]⟩ = ± r`, with one sign for all surfaces. We claim `|r| <= D(q) · (-χ(S_1'))`. Let the genus of `S_1'` be `g`. Then `|r| = |Σ q(ρ̂(γ_i))|`; the product of the `p` elements `ρ̂(γ_i)·(-q(ρ̂(γ_i)))`, which have `q = 0`, and of the `g` commutators is central with value `r`. So `|r| <= gD(q) + (g + p - 1)D(q) = (-χ(S_1') + 1) D(q)`. Go to a connected cover of degree `d`: `r` and `χ` are multiplied by `d`. Divide by `d` and let `d → ∞`. If `p = 0`, the same argument gives `|⟨e, [S_1]⟩| <= D(q)(-χ(S_1))`. Sum over all components: `n‖α‖ <= 2(1 + η)(-χ(S'))`, and `-χ(S') = -χ(S) + b`. Let `η → 0`. ∎

So Theorem 1 follows once `b` is small compared with `-χ(S)`.

## 4. Bands

Let `S'` be a puncturing. Consider the union of the components of `S'` that have holes, and choose an ideal triangulation: disjoint arcs that begin and end at the holes and cut the surface into triangles. There are `2|χ|` triangles and `6|χ|` corners, where `|χ| = |χ(S')|` (components without holes only make `|χ(S')|` larger). A *corner* is a piece of a hole's boundary between two neighbouring arcs.

Let `S̃'` be the universal cover of such a component, `ρ : π_1 → H` the given map. Each boundary line `ℓ` of `S̃'` belongs to a coset `Y_ℓ ∈ 𝒴`: if the stabiliser of `ℓ` is generated by `γ` and `ρ(γ) = g t^(mk) g^(-1)`, then `Y_ℓ = gE`. This is well defined and equivariant.

An *aligned arc* is an arc in `S'` between holes, without self-crossings, which has a lift from `ℓ` to `ℓ' ≠ ℓ` with `Y_ℓ = Y_(ℓ')`.

For a lifted arc `a` of the triangulation with ends on `ℓ_1, ℓ_2` and for `Y ∈ L(Y_(ℓ_1), Y_(ℓ_2))` let `J_Y(a)` be the open interval of all points of `R_Y` between `p_Y(Y_(ℓ_1))` and `p_Y(Y_(ℓ_2))` with distance more than `K` from both. A *state* on `a` is a pair `(Y, x)` with `x ∈ J_Y(a)`. If `Y_(ℓ_1) = Y_(ℓ_2)` there are no states on `a`. By Lemma 1 the states on `a` are linearly ordered: first by `Y`, then by the position of `x` on the way from `p_Y(Y_(ℓ_1))` to `p_Y(Y_(ℓ_2))`. So we can draw them, in this order and equivariantly, as different points of `a`. By (L2) the states modulo `π_1` have finite total length. We always leave out a set of measure zero, so that `x` is never one of the countably many points `p_Y(X)` or at distance exactly `K` from one.

**Moves.** Let `Δ` be a lifted triangle with corners at `ℓ_1, ℓ_2, ℓ_3`, write `Y_i` for `Y_(ℓ_i)` and `p_Y(i)` for `p_Y(Y_i)`. A state `(Y, x)` on the side 12 moves through `Δ` as follows.

- If `Y = Y_3`, it moves to the corner at `ℓ_3` and ends there.
- If `Y ≠ Y_3`, then `x` lies between `p_Y(3)` and exactly one of `p_Y(1)`, `p_Y(2)`, say `p_Y(1)`. If `(Y, x)` is a state on the side 13, it moves there. If not, it dies.

In the other direction, the states that start at the corner of `ℓ_3` are the states `(Y_3, x)` on the side 12. All moves are reversible and keep length.

**Lemma 3.** The states on one side of `Δ` that die in `Δ` have total length at most `4K`.

*Proof.* Let `(Y, x)` on 12 die on the way to 13. Then `x` is within `K` of `p_Y(1)` or `p_Y(3)`, and not of `p_Y(1)` or `p_Y(2)`. So `|x - p_Y(3)| <= K` and `p_Y(3)` is different from `p_Y(1)` and `p_Y(2)`. Call such `Y ∈ L(Y_1, Y_2)` exceptional. Each contributes at most `2K`. We show that there are at most two. Suppose `Y < Y' < Y''` are exceptional. The point `p_(Y')(3)` has distance more than `K` from `p_(Y')(1) = p_(Y')(Y)` or from `p_(Y')(2) = p_(Y')(Y'')`. In the first case (L1) gives `p_Y(3) = p_Y(Y') = p_Y(2)`, in the second case `p_(Y'')(3) = p_(Y'')(Y') = p_(Y'')(1)`. Both are excluded. ∎

**Lemma 4.** Draw every move as a straight segment in `Δ`. Then no two moves cross.

*Proof.* *Two moves from the side 12.* Let `s = (Y, x) < s' = (Y', x')` on 12, counted from `ℓ_1`. Suppose `s'` moves to 13. If `Y = Y'`, then `x` lies between `p_Y(1)` and `x'`, so `s` moves to 13 or dies, and comes before `s'` there. If `Y < Y'`, then `|p_(Y')(3) - p_(Y')(1)| > |x' - p_(Y')(1)| > K` and `p_(Y')(1) = p_(Y')(Y)`. So `Y ≠ Y_3`, that is, `s` does not move to the corner 3, and (L1) gives `p_Y(3) = p_Y(Y') = p_Y(2)`. So `s` moves to 13. It comes before `s'` there, because `p_(Y')(Y) = p_(Y')(1)`. By symmetry: if `s` moves to 23, then `s'` moves to 23 or dies, and the order is kept. Two states that move to the corner 3 keep their order if the end points on the corner are chosen in this order.

*A move between the corner 3 and the side 12, and a move from 13 to 23.* The first gives `p_Y(1) ≠ p_Y(2)` for `Y = Y_3`. For the second let `(Y', x')` be the state. Then `|p_(Y')(3) - p_(Y')(1)| > K` and `|p_(Y')(3) - p_(Y')(2)| > K`. By (L1) `p_Y(1) = p_Y(Y') = p_Y(2)`, a contradiction. So they do not occur together.

*A move from the corner 3 to 12 and one from the corner 1 to 23.* The first gives `|p_(Y_3)(1) - p_(Y_3)(2)| > 2K`, so `p_(Y_1)(Y_2) = p_(Y_1)(Y_3)`. The second says that these two points are different.

All other pairs of moves are of these kinds, up to the names of the corners. ∎

A *leaf* is a maximal chain of moves that starts at a corner. It crosses each triangle from one side to another, so in `S̃'` it never comes back. Leaves are simple curves in `S'`. For by Lemma 4 a leaf can meet itself only by passing a state twice. Moves are reversible and a starting state has no predecessor, so it would pass the state in the two opposite directions. Then some `g ∈ π_1(S')` turns a piece of the lifted leaf around, `g^2` fixes an arc of the triangulation, so `g^2 = 1` and `g = 1`; but the lifted leaf never comes back. In the same way two leaves are disjoint or equal up to direction. Leaves do not meet arcs of the triangulation with `Y_(ℓ_1) = Y_(ℓ_2)`, because there are no states on them. If it reaches a corner at the end, it is an aligned arc: it starts at `ℓ` with `Y = Y_ℓ`, ends at `ℓ'` with `Y_(ℓ') = Y`, and `ℓ' ≠ ℓ` because every crossed arc separates `S̃'`.

Almost every leaf is finite. For the moves are injective and keep length, the total length of states (with direction) is finite, and no state moves into a starting state from behind; a set of positive length of infinite leaves would have infinitely many disjoint images of the same length.

## 5. Holes without aligned arcs

Call a hole `B_i` *bad* if an arc of the triangulation that is aligned ends there, or if a leaf that starts there ends at a corner. Otherwise it is *good*. Every bad hole is an end of an aligned arc, and we can choose these aligned arcs pairwise equal or disjoint.

**Lemma 5.** The number of good holes is at most `36 K |χ(S')| / m`.

*Proof.* Let `B_i` be good, `ℓ` a lift, `Y = Y_ℓ`. Let `a_j`, `j ∈ Z`, be the lifted arcs that end on `ℓ`, in their order, and `ℓ_j` the other end line of `a_j`. A generator `γ` of the stabiliser of `ℓ` shifts `j` by the number `c_i` of corners at `B_i`. Since `B_i` is good, `Y_(ℓ_j) ≠ Y`, so the points `p_j = p_Y(Y_(ℓ_j))` are defined. And `ρ(γ)` moves `R_Y` by `m k_i`. So the intervals between `p_j` and `p_(j+1)` cover `R_Y`, and `R_Y/⟨ρ(γ)⟩` has length `m|k_i|`. The lines `ℓ, ℓ_j, ℓ_(j+1)` are the corners of a triangle. A point `x` between `p_j` and `p_(j+1)` is the start of a leaf, unless it is within `K` of `p_j` or `p_(j+1)`. So the starting states at `B_i` have total length at least `m|k_i| - 2K c_i >= m - 2Kc_i`.

Almost all leaves that start at good holes are finite and do not end at a corner. So they die. By Lemma 3 the total length of dying states is at most `3 · 4K` for each triangle, together `24K|χ|`. The sum of all `c_i` is at most `6|χ|`. So `m · #good <= 24K|χ| + 12K|χ|`. ∎

## 6. Three repairs

Let `(S, n)` be a surface with `[S] = nᾱ` and with a puncturing with `b` holes, and let `b_bad` be the number of bad holes. For each bad hole choose an aligned arc as above. There are three kinds of bad holes:

- (a) the chosen arc joins `B_i` to a different hole;
- (b) the arc `w` begins and ends at `B_i`, and the closed curve `u_i` that runs along `w` and through `Δ_i` bounds a disc in `S`;
- (c) the same, but `u_i` bounds no disc in `S`.

In (b) and (c) let `A_i` be a thin annulus around `Δ_i ∪ w`. For different `i` these annuli are disjoint. Let `w` lift to an arc from `ℓ` to `ℓ' = gℓ`, `g ∈ π_1(S')`. Then `ρ(g)` maps `Y = Y_ℓ` to `Y_(ℓ') = Y`, so `ρ(g) ∈ E_Y`. The two boundary curves of `A_i` are conjugate to `g` and `gγ` for a generator `γ` of the stabiliser of `ℓ` (for a suitable choice of `g`). So both map into `E_Y`.

**Lemma 6.** Let `m >= 4`. There is a surface `(S*, n*)` with a puncturing with `b*` holes such that `[S*] = n*ᾱ`, `-χ(S*)/n* <= -χ(S)/n` and `b*/n* <= b/n - b_bad/(6n)`.

*Proof.* One of the three kinds has at least `b_bad/3` holes. We repair only this kind and show that `b/n` goes down by half of their number, divided by `n`.

*(a)* The holes and the chosen arcs between different holes form a graph. Take a maximal forest in it. Each hole of kind (a) lies in a tree with `x >= 2` holes. The neighbourhood of the discs and arcs of this tree is a disc. All lines along a lift of the tree have the same `Y`. So the boundary of the disc maps to a product of elements of `⟨t_Y^m⟩`, that is, to a power of `t_Y^m`. Replace the `x` holes by this one hole, or by none if the power is trivial. The number of holes goes down by at least `x - 1 >= x/2`. The surface `S` and its class do not change.

*(b)* The curve `u_i` bounds a disc `D` in `S`, and `D_i = D ∪ A_i` is a disc. It contains `Δ_i` and at least one more `Δ_j`. Otherwise `w` and a piece of `B_i` bound a disc in `S'`, and the lift of `w` returns to the same line, against `ℓ' ≠ ℓ`. The boundary of `D_i` maps to an element of `E_Y` which is trivial in `H_m`, so to a power of `t_Y^m` by Fact 2. So all holes in `D_i` can be replaced by one hole or none. The discs `D_i` have disjoint boundaries and no component of `S` is a sphere, so two of them are disjoint or one contains the other. Do this for the outermost ones. Every hole of kind (b) lies in one of them, and `x >= 2` holes become at most one. The surface and its class do not change.

*(c)* Cut `S` along the boundary curves of all the annuli `A_i`, for `B_i` of kind (c). No piece is a disc, so every piece `U` has `χ(U) <= 0`, and `Σ_U χ(U) = χ(S)`, where `U` runs through the pieces other than the `A_i`. Let `P = |E/⟨t^m⟩|`; this is finite and a multiple of `m`, so `P >= m >= 4`. The `P`-th power of every cutting curve maps to a power of `t_Y^m`, so it is trivial in `H_m`. So every cutting curve bounds a rational chain in `BH_m`: `1/P` times a disc. Close all pieces with these chains. (A piece without cutting curves is a component of `S`. It is taken as it is: `Û = U`, `d_U = 1`, `h = 0`.) Then `[S]` is the sum of the classes of the closed pieces. A closed annulus is `1/P` times a sphere, so its class is zero. This holds for all `A_i` and for all `U` that are annuli. Let `χ(U) < 0`. The orbifold that arises from `U` by gluing a disc with a cone point of order `P` to every boundary curve is good, even hyperbolic, so it has a finite cover `Û` that is a closed surface; let its degree be `d_U`. The cone points have order exactly `P`. So over each boundary curve of `U` there are `d_U/P` closing discs in `Û`, and the boundary of each of them covers the curve `P` times. Then `χ(Û) = d_U (χ(U) + h/P) >= d_U χ(U)`, where `h` is the number of boundary curves, and `Û` maps to `BH_m` with class `d_U` times the class of the closed piece `U`. Let `d` be a common multiple of all `d_U`. Let `S*` consist of `d/d_U` copies of `Û` for every `U` with `χ(U) < 0`. Then `[S*] = d[S] = dnᾱ`, and `-χ(S*) <= -d Σ_U χ(U) = -d χ(S)`. The holes of `S*` are: `d` copies of each hole of `S'` that does not lie in some `A_i`, and at most one hole in each closing disc, because its boundary maps to a power of `t_Y^m`. If `b_c` is the number of holes of kind (c), there are `2b_c` cutting curves and at most `2b_c d/P` closing discs. So `b* <= d(b - b_c + 2b_c/P) <= d(b - b_c/2)`. ∎

## 7. End of the proof of Theorem 1

Let `S_0 → BH_m` be a surface with `[S_0] = n_0 ᾱ`, and `v = -χ(S_0)/n_0`. Consider all `(S, n)` with a puncturing, `[S] = nᾱ` and `-χ(S)/n <= v`. Let `β` be the infimum of `b/n`. Let `κ > 0` and choose one with `b/n <= β + κ`. By Lemma 6 `b_bad <= 6κn`. By Lemma 5 and `|χ(S')| = -χ(S) + b`

`m(b - 6κn) <= 36K(vn + b)`, so `b/n <= (36Kv + 6κm)/(m - 36K)` for `m > 36K`.

By Lemma 2 `‖α‖ <= 2(v + b/n)`. Let `κ → 0`: `‖α‖ <= 2v · m/(m - 36K)`. The infimum of `2v` over all `S_0` is `‖ᾱ‖`. So `‖ᾱ‖ >= (1 - 36K/m)‖α‖`. ∎

## 8. Torsion groups

**Theorem 2.** Let `Γ` be a non-elementary hyperbolic group and `0 < ε < 1`. Then `Γ` has an infinite quotient `G` in which every element has finite order, such that `‖α‖_G >= (1 - ε)‖α‖_Γ` for all `α ∈ H_2(Γ)`, and `H_b^2(G; R)` has infinite dimension.

*Proof.* We use two known facts about a hyperbolic group `Q`. First, `‖·‖` is a norm on the finite-dimensional space `H_2(Q)`, because `H_b^2(Q) → H^2(Q)` is onto (Gromov; Neumann-Reeves; Mineyev). Second, if `Q` is non-elementary, there is a homogeneous quasimorphism on `Q` that is not a homomorphism (Epstein-Fujiwara).

*A new class.* Let `Q` be a non-elementary hyperbolic group. Take such a quasimorphism `q`. Since `D(q) = sup |q([x, y])|`, there is a commutator `t` with `q(t) ≠ 0`. It has infinite order, and `t^k` is not conjugate to `t^(-k)` for `k ≠ 0`. So the sign in (1) is always `+`. Let `λ : N → R` be the homomorphism with `λ(s t^m s^(-1)) = 1` for all `s ∈ T`. By (1) `λ(h t^m h^(-1)) = 1` for all `h`. So `λ` is invariant under conjugation by `Q`, and the class of `t^m` in the coinvariants `H_1(N)_Q` is not zero. Its image in `H_1(Q)` is zero, since `t` is a commutator. By the exact sequence `H_2(Q) → H_2(Q_m) → H_1(N)_Q → H_1(Q)` the space `H_2(Q_m)` is larger than the image of `H_2(Q)`.

*The sequence.* Choose numbers `0 < ε_k < 1` with `∏(1 - ε_k) >= 1 - ε`. Let `g_1, g_2, …` be all elements of `Γ`. Let `Γ_0 = Γ`. If `k` is even, make `Γ_(k+1)` from `Γ_k` by killing `t^m` with `t` as in the last paragraph. If `k = 2j - 1` is odd, look at the image of `g_j` in `Γ_k`. If it has finite order, let `Γ_(k+1) = Γ_k`. If not, call it `t` and kill `t^m`. In each step choose `m` so large that `Γ_(k+1)` is hyperbolic and that Theorem 1 holds with `C/m <= ε_k`. By Theorem 1 the maps `H_2(Γ_k) → H_2(Γ_(k+1))` are injective. After the first step `H_2(Γ_k) ≠ 0` with a nonzero norm, so `H_b^2(Γ_k) ≠ 0`, `Γ_k` is not amenable, and it is non-elementary. So the construction never stops.

*The limit.* Let `G` be the direct limit. It is generated by the images of generators of `Γ`, and every element has finite order. Homology commutes with direct limits, and a cycle or a chain in `G` already lives in some `Γ_k`. So the norm of a class in `H_2(G)` is the limit of its norms in `H_2(Γ_k)`. So `H_2(G)` is the increasing union of the spaces `H_2(Γ_k)`, and `‖α‖_G >= ∏_(i >= k)(1 - ε_i) ‖α‖_(Γ_k) > 0` for `0 ≠ α ∈ H_2(Γ_k)`. The dimension of `H_2(Γ_k)` goes up in every even step. So `H_2(G)` with `‖·‖` is a normed space of infinite dimension.

Every bounded linear function `φ` on this normed space comes from a bounded cocycle: extend `z ↦ φ([z])` from the 2-cycles to all 2-chains with the same bound (Hahn-Banach); it vanishes on boundaries, so it is a cocycle. So `H_b^2(G; R)` maps onto the dual space, which has infinite dimension. (The map is injective: its kernel comes from homogeneous quasimorphisms, and these are zero on a torsion group.) Since `H_b^2(G; R) ≠ 0`, `G` is not amenable, so it is infinite. ∎

## 9. What is used

From the literature: the projection theorem (Fact 1), Dehn filling and the Cohen-Lyndon property (Fact 2), the description of the norm by surfaces, Bavard's lemma and Culler's identity, surjectivity of the comparison map for hyperbolic groups, and quasimorphisms on hyperbolic groups. The rest is proved here.
