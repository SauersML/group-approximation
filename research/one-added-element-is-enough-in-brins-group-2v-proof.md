---
rg: 2
id: one-added-element-is-enough-in-brins-group-2v-proof
kind: route
title: Direct all edges x – xz by a system of implications in two variables, and take for z a baker's map that reads from one coordinate and stores in the other
target: one-added-element-is-enough-in-brins-group-2v
requires: []
---

Products of homeomorphisms are applied from right to left.

## 1. Proof of Lemma 1

Let `G`, `F`, `R`, `z` be as in Lemma 1. Note that `R = R⁻¹`, and `f⁻¹ ∈ R ∪ {1}` for `f ∈ F`, since `1 ∈ F`. By (P) with `n = 1` we have `z ∉ F`. Put `T = F ∪ {z}`.

**Step 1. Directions.** *There is a set `M ⊂ G` such that for all `y ∈ G`*

1. *`y ∈ M` implies `yz⁻¹rz ∉ M` for all `r ∈ R`;*
2. *`y ∉ M` implies `yr ∈ M` for all `r ∈ R`;*
3. *`y ∈ M` implies `yz⁻¹r ∈ M` for all `r ∈ R ∪ {1}`;*
4. *`y ∉ M` implies `yrz ∉ M` for all `r ∈ R ∪ {1}`.*

*Proof.* We look for a function on `G` with the values "true" (in `M`) and "false" (not in `M`). The contrapositive of rule 1 for `r` is rule 1 for `r⁻¹`: if `x = yz⁻¹rz` is true, then `y = xz⁻¹r⁻¹z` is false. In the same way rule 2 is its own contrapositive, and rules 3 and 4 are contrapositives of each other. So the list of rules is closed under contraposition. As a table:

| Rule | from | multiply by | to |
|---|---|---|---|
| 1 | true | `z⁻¹rz`, `r ∈ R` | false |
| 2 | false | `r ∈ R` | true |
| 3 | true | `z⁻¹r`, `r ∈ R ∪ {1}` | true |
| 4 | false | `rz`, `r ∈ R ∪ {1}` | false |

*There is no chain of rules that leads from "y is true" to "y is false".* Suppose there is one. Write down the factors with which `y` is multiplied. The first rule starts at a true element, so it is rule 1 or 3, and its factor begins with `z⁻¹`. The last rule ends at a false element, so it is rule 1 or 4, and its factor ends with `z`. Now look at what stands between two consecutive letters `z^{±1}` in the whole product.

- Inside a factor `z⁻¹rz` of rule 1 there is `r ≠ 1`.
- When a true element has been reached and a rule follows, the next factor begins with `z⁻¹`. The true element was reached by rule 3, then the end of the product is `z⁻¹r` with `r ∈ R ∪ {1}`, and between the two letters `z⁻¹` there is one element of `R ∪ {1}`. Or it was reached by rule 2 from a false element; this false element is not the first one of the chain, so it was reached by rule 1 or 4, the end of the product is `z r` with `r ≠ 1`, and between `z` and `z⁻¹` there is one element of `R`.
- When a false element has been reached and rule 4 follows, the end of the product is `z`, the next factor is `rz` with `r ∈ R ∪ {1}`, and between the two letters `z` there is one element of `R ∪ {1}`.

So the product `w` of all factors is a word as in (W). From `yw = y` we get `w = 1`, a contradiction.

*Existence.* Consider partial functions `m` from `G` to {true, false} that are closed under the rules: if a rule applies to a value of `m`, then its conclusion is also a value of `m`. By Zorn's lemma there is a maximal one. Suppose that `y` has no value under it. Add "y is true" and everything that follows from it by chains of rules. If both "x is true" and "x is false" follow, then by contraposition "y is false" follows from "x is true", so there is a chain from "y is true" to "y is false", which is impossible. If a consequence "x has the value a" contradicts `m(x)`, then by contraposition "y is false" follows from the value `m(x)`; since `m` is closed, `y` has a value under `m`, a contradiction. So we get a larger closed partial function, against maximality. Hence `m` is defined everywhere. Let `M` be the set of true elements. ∎

**Step 2. A sparse set.** Put `A = Mz⁻¹ = {c : cz ∈ M}`, `B = G ∖ M` and `I = A ∪ B`. Then `G` is the disjoint union of `Az = M` and `B`. *If `i, i′ ∈ I` are different, then `i⁻¹i′ ∉ R`; and `A ∩ B = ∅`.* Indeed, let `c ∈ A`, so `y = cz ∈ M`, and `r ∈ R`. By rule 1, `crz = yz⁻¹rz ∉ M`, so `cr ∉ A`. By rule 3, `cr = yz⁻¹r ∈ M`, so `cr ∉ B`, also for `r = 1`. For `y ∈ B` rule 2 gives `yr ∉ B`. The remaining case, `y ∈ B` and `yr = c ∈ A`, is `y = cr⁻¹`, which was excluded.

In particular *every `x ∈ G` lies in `iF` for at most one `i ∈ I`*: if `x = if = i′f′`, then `i⁻¹i′ = ff′⁻¹ ∈ R ∪ {1}`, so `i = i′`.

**Step 3. The tiling.** Define a partial function `π` from `I` to `I`:

- for `c ∈ A` let `π(c)` be the element `i ∈ I` with `cz ∈ iF`, if there is one;
- for `y ∈ B` let `π(y) = yz⁻¹`, if this lies in `I`.

*`π` has no cycles*, also none of length 1 or 2. If `y ∈ B` and `π(y) = yz⁻¹` is defined, then `π(y) ∉ A`, since otherwise `y ∈ Az = M`. So `π(y) ∈ B`. Hence a cycle that contains an element of `B` lies in `B`, and we get `z⁻ⁿ = 1` for some `n ≥ 1`. This contradicts (P) with `f_1 = … = f_n = 1`. A cycle in `A` satisfies `π(c) = czf⁻¹` with `f ∈ F` at each step, so we get a product as in (P) that is equal to `1`, a contradiction.

So the graph with vertex set `I` and edges between `i` and `π(i)` is a forest: a closed path in it would have as many edges as vertices, and each vertex has at most one edge that leaves it, so it would be a cycle of `π`. Each of its components contains at most one element at which `π` is not defined. (Two such elements would be joined by a path. Each vertex has at most one edge that leaves it, a path with `p` edges has `p + 1` vertices, and each edge leaves one of them, so at most one vertex of the path has no leaving edge in the path.) Color each component with two colors such that neighbors have different colors, and call one color "in", such that an element at which `π` is not defined gets the color "in". Let `D` be the set of all elements with color "in". Then for all `i ∈ I`:

`i ∈ D` if and only if not (`π(i)` is defined and lies in `D`).  (∗)

*`G` is the disjoint union of the sets `dT`, `d ∈ D`.* Let `x ∈ G`. We count the pairs `(d, t)` with `d ∈ D`, `t ∈ T` and `x = dt`.

- Let `x ∈ M = Az`, and `c = xz⁻¹ ∈ A`. The pair with `t = z` occurs if and only if `c ∈ D`. A pair with `t ∈ F` has `x = cz ∈ dF` with `d ∈ D ⊂ I`, so `d = π(c)`; it occurs if and only if `π(c)` is defined and lies in `D`. By (∗) exactly one pair occurs.
- Let `x ∈ B`. The pair with `t = z` occurs if and only if `xz⁻¹ ∈ D`, that is, if `π(x)` is defined and lies in `D`. A pair with `t ∈ F` has `x ∈ dF` with `d ∈ I`. But also `x ∈ xF` and `x ∈ I`, since `1 ∈ F`. So `d = x`, and the pair occurs if and only if `x ∈ D`. By (∗) exactly one pair occurs. ∎

## 2. Proof of Theorem 2: the element z

Let `G` be as in Theorem 2. A homeomorphism `h: A → B` between clopen sets `A, B ⊂ X` is called *allowed* if `A` is a finite disjoint union of clopen sets on each of which `h` agrees with an element of `G`. Restrictions to clopen sets, compositions and inverses of allowed maps are allowed, and so are finite unions of allowed maps with disjoint domains and disjoint images. An allowed homeomorphism `X → X` lies in `G`, by cut and paste.

Let `F ⊂ G` be finite with at least two elements. If `f_0 ∈ F` and `f_0⁻¹F ∪ {z′}` is a tile, then `F ∪ {f_0z′}` is a tile. So we may assume `1 ∈ F`. Let `R = FF⁻¹ ∖ {1}` and `S = R ∪ {1}`. Then `R` is a nonempty finite set and `S = S⁻¹`.

**Places.** For `b ∈ R` and `ε ∈ {+, −}` we choose nonempty clopen sets `H_b^ε ≠ X` such that

- (a) for `s, s′ ∈ S` either `s = s′` on `H_b^ε`, or `sH_b^ε ∩ s′H_b^ε = ∅`;
- (b) `bH_b^ε ∩ H_b^ε = ∅`;
- (c) for different pairs `(b, ε)` the sets `SH_b^ε = ⋃_{s∈S} sH_b^ε` are disjoint.

This is possible. For a homeomorphism `g` let `X_g` be the set of all `x` with `gx ≠ x` or with `g = id` in a neighborhood of `x`. It is open and dense. So the intersection `X′` of the sets `X_g` with `g ∈ SS` is open and dense; for (a) note that `s⁻¹s′ ∈ SS`. The set of all `x ∈ X′` with `bx ≠ x` is open and not empty, so it is infinite. Hence we can choose one after another points `x_b^ε ∈ X′` with `bx_b^ε ≠ x_b^ε` such that the finite sets `Sx_b^ε` are pairwise disjoint. Small clopen neighborhoods `H_b^ε` of these points do what we want.

**Coordinates.** Let `K ≅ C × C × Y` be as in the third property. Since all pieces are alike, there are allowed homeomorphisms `φ_b^ε: K → H_b^ε`. A *label* is a triple `ℓ = (b, ε, σ)`, where `σ` is the restriction of an element of `S` to `H_b^ε`. We write `σ = 1` for the restriction of the identity. The *region* of `ℓ` is `E_ℓ = σ(H_b^ε)`. By (a) and (c) different labels have disjoint regions. The point `σφ_b^ε(u, v, y)` of `E_ℓ` has the *coordinates* `(u, v, y) ∈ C × C × Y`. So if `s ∈ S` and `x ∈ H_b^ε`, then `sx` has the same coordinates in its region as `x` in `H_b^ε`.

Let `H^ε = ⋃_b H_b^ε`, and let `E` be the union of all regions with `σ ≠ 1`. The sets `H^+`, `H^−`, `E` are disjoint. Let `Λ^ε` be the set of labels of the regions in `H^ε ∪ E`.

**Reading and storing.** For every finite nonempty set `J` there are finite words `w_j`, `j ∈ J`, such that `C` is the disjoint union of the sets `w_jC`. Choose such words `β_b` for `b ∈ R`, words `λ_ℓ^+` for `ℓ ∈ Λ^+`, and words `λ_ℓ^−` for `ℓ ∈ Λ^−`. Define

`θ^ε: H^ε ∪ E → H^ε`,  (point of `E_ℓ` with coordinates `(β_b u, v, y)`) ↦ (point of `H_b^ε` with coordinates `(u, λ_ℓ^ε v, y)`).

It is bijective, since a point of `E_ℓ` determines `b`, and a point of `H_b^ε` determines `ℓ`. *It is allowed.* On the set of all points of `E_ℓ`, `ℓ = (b′, ε′, σ)`, whose first coordinate begins with `β_b`, it is a composition of `σ⁻¹`, `(φ_{b′}^{ε′})⁻¹`, the map `(β_b u, v, y) ↦ (u, λ_ℓ^ε v, y)` between clopen subsets of `K`, and `φ_b^ε`. For the third map cut its domain into the two halves in which `u` begins with `0` and with `1`. On each half it is the product of `id_Y` and a map from a rectangle in `C × C` to a rectangle in `C × C` by replacing prefixes, and both rectangles are different from `C × C`. Such a map is the restriction of an element of `2V`: cut the complements of the two rectangles into the same number of rectangles.

Now let `z: X → X` be

- `θ^+` on `H^+ ∪ E`, with image `H^+`;
- `(θ^−)⁻¹` on `H^−`, with image `H^− ∪ E`;
- the identity on the rest of `X`.

This is a bijection from `H^+ ∪ E ∪ H^−` to itself and the identity outside, so it is an allowed homeomorphism of `X`, and `z ∈ G`. Moreover `z⁻¹ = θ^−` on `H^− ∪ E`.

**One step.** *Let `s ∈ S`, `b ∈ R`, let `δ, ε` be signs, and `x ∈ H_b^δ`. Suppose that either `s = b`, or `s = 1` and `ε = δ`. If the first coordinate of `x` is `β_{b′}u`, then `z^ε s x` lies in `H_{b′}^ε`. Its first coordinate is `u`, and its second coordinate begins with `λ_ℓ^ε`, where `ℓ` is the label `(b, δ, s|H_b^δ)`.* (Here `z^+ = z` and `z^− = z⁻¹`.) Indeed, `sx` lies in `E_ℓ` and has the same coordinates as `x`. If `s = b`, then `s` is not the identity on `H_b^δ`, by (b), so `E_ℓ ⊂ E`. If `s = 1`, then `E_ℓ = H_b^δ ⊂ H^ε`. In both cases `sx` lies in `H^ε ∪ E`, where `z^ε = θ^ε`.

**The words (W) are not trivial.** Let `w = z^{ε_1} r_1 z^{ε_2} r_2 ⋯ r_{n−1} z^{ε_n}` be as in (W), with `ε_1 = −`, `ε_n = +`. For `2 ≤ i ≤ n` let `c_i = r_{i−1}` if `r_{i−1} ≠ 1`; otherwise, and for `i = 1`, let `c_i ∈ R` be arbitrary. Take a point `x ∈ H^+` whose first coordinate begins with `β_{c_n} β_{c_{n−1}} ⋯ β_{c_1}`. By "One step" with `s = 1` and `δ = ε = +`, `z^{ε_n}x` lies in `H_{c_n}^{ε_n}`, and its first coordinate begins with `β_{c_{n−1}} ⋯ β_{c_1}`. Then apply `z^{ε_{n−1}} r_{n−1}`: either `r_{n−1} = c_n`, or `r_{n−1} = 1` and then `ε_{n−1} = ε_n`. So we come to `H_{c_{n−1}}^{ε_{n−1}}`, and so on. In the end `wx` lies in `H^{ε_1} = H^−`. Since `x ∈ H^+`, we have `wx ≠ x`.

**The words (P) are not trivial.** Let `w = z s_1 z s_2 ⋯ z s_n` with `s_i = f_i⁻¹ ∈ S`. For `1 ≤ i ≤ n` let `c_i = s_i` if `s_i ≠ 1`, and otherwise let `c_i ∈ R` be arbitrary; let also `c_0 ∈ R` be arbitrary. Take a point `x ∈ H_{c_n}^+` whose first coordinate begins with `β_{c_{n−1}} ⋯ β_{c_0}`. As before we see that the point `z s_i ⋯ z s_n x` lies in `H_{c_{i−1}}^+` for `i = n, …, 1`. By the last step the second coordinate of `wx ∈ H_{c_0}^+` begins with `λ_ℓ^+`, where `ℓ = (c_1, +, s_1|)` does not depend on the second coordinate of `x`. The set `Λ^+` contains at least two labels, `(b, +, 1)` and `(b, +, b|)` for any `b ∈ R`. So we can choose the second coordinate of `x` such that it begins with `λ_{ℓ′}^+` for some `ℓ′ ≠ ℓ`. Then `wx ≠ x`.

So `z` satisfies (P) and (W), and by Lemma 1 `F ∪ {z}` is a tile of `G`.

**The number.** A set with one element is a tile. So `k(G) ≤ 1`. To see `k(G) ≥ 1`, take an element `g ∈ G` of order 3, which exists since `2V` contains such elements. If `{1, g}` were a tile, then every coset `x{1, g, g²}` would be a disjoint union of sets with two elements, `c{1, g}`, since `c` and `cg` lie in the same coset. But 3 is odd. So `k(G) = 1`.

## 3. The examples

*Brin's groups `nV`, `n ≥ 2`, on `X = Cⁿ`.* A *brick* is a product of `n` sets `α_iC`. Elements of `nV` map the bricks of a finite partition to the bricks of another one by replacing prefixes. Cut and paste: refine the given clopen partition and the partitions that belong to the finitely many elements of `nV` to one partition into bricks; the restriction of a prefix replacement to a smaller brick is a prefix replacement. All pieces are alike: every nonempty clopen set is a finite disjoint union of bricks, and cutting one brick into two raises the number by one. So we can cut `A` and `B` into the same number of bricks, and also their complements, which are not empty. Two directions: let `K = 0C × C × C^{n−2}`, with the homeomorphism `(0u, v, y) ↦ (u, v, y)` to `C × C × Y`, `Y = C^{n−2}` (one point if `n = 2`).

*All homeomorphisms of the Cantor set.* Cut and paste is clear. Any two nonempty clopen sets are homeomorphic to the Cantor set, and so are their complements if these are not empty. For the third property let `K` be any nonempty clopen set different from `X`; it is homeomorphic to `C × C`.

## 4. Proof of Proposition 4

Let `x = a^N b^N`, so `z = x²`. Let `r ∈ G` have length less than `N`. All words are words in the basis. We look at the reduced forms of four products.

- `x r x`, for all `r`. Write `r = b^{−i} r′ a^{−j}` as a reduced word, with `i ≥ 0` as large as possible, and then `j ≥ 0` as large as possible. Then `i, j < N`, and `x r x = a^N b^{N−i} r′ a^{N−j} b^N`. This word is reduced: `r′` does not begin with `b⁻¹` and does not end with `a⁻¹`, and if `r′ = 1`, then `b^{N−i} a^{N−j}` is reduced.
- `x⁻¹ r x⁻¹`, for all `r`. This is the inverse of `x r⁻¹ x`.
- `x⁻¹ r x`, for `r ≠ 1`. If `r = a^i`, then `i ≠ 0` and `x⁻¹ r x = b^{−N} a^i b^N` is reduced. Otherwise write `r = a^i r′ a^j` as a reduced word, where `r′ ≠ 1` neither begins nor ends with `a` or `a⁻¹`. Then `|i|, |j| < N`, and `x⁻¹ r x = b^{−N} a^{i−N} r′ a^{N+j} b^N` is reduced.
- `x r x⁻¹`, for `r ≠ 1`. In the same way with the roles of `a` and `b` exchanged: `a^N b^i a^{−N}`, or `a^N b^{N+i} r′ b^{j−N} a^{−N}`.

In all four cases, `x^ε r x^δ` with signs `ε, δ`, *the reduced form begins with the first letter of `x^ε` and ends with the last letter of `x^δ`.* (∗∗)

Now let `w = z^{ε_1} r_1 z^{ε_2} ⋯ r_{n−1} z^{ε_n}` with `n ≥ 1`, where all `r_i` have length less than `N`, and `r_i ≠ 1` whenever `ε_i ≠ ε_{i+1}`. Since `z^ε = x^ε x^ε`, we have

`w = x^{ε_1} · (x^{ε_1} r_1 x^{ε_2}) · (x^{ε_2} r_2 x^{ε_3}) ⋯ (x^{ε_{n−1}} r_{n−1} x^{ε_n}) · x^{ε_n}`,

and `w = x^{ε_1} x^{ε_1}` for `n = 1`. Put the reduced forms of the brackets into this product. By (∗∗) two neighboring factors meet as in `x^ε x^ε`, where nothing cancels. So this is the reduced form of `w`. It begins with `x^{ε_1}` and ends with a separate factor `x^{ε_n}`, hence *`w` has length at least `4N`.* (∗∗∗)

Let `F` be a finite set of words of length at most `ρ` with `1 ∈ F`. The elements of `R = FF⁻¹ ∖ {1}` have length at most `2ρ < N`. So words of the form (W) are not trivial by (∗∗∗). If a word (P) were trivial, then `z f_1⁻¹ z ⋯ f_{n−1}⁻¹ z = f_n`. The left side has length at least `4N`, the right side at most `ρ`, a contradiction. By Lemma 1 `F ∪ {z}` is a tile. ∎
