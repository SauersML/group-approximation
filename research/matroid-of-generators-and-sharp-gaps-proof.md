---
rg: 2
id: matroid-of-generators-and-sharp-gaps-proof
kind: route
title: "Cocycles with values in a skew field make the generators a matroid; a separation gives a cocycle that shortens every relation between the two parts; Edmonds' theorem spreads independent sets evenly and gives the isoperimetric gap; one circuit and the estimate for Magnus markings give the growth gap"
target: matroid-of-generators-and-sharp-gaps
requires: []
---

Notation as in the claim. `n = |X|`, so `|S| = 2n`, because `G` is torsion-free. `U` is the ring of operators affiliated with the von Neumann algebra of `G`, and `ZG ⊂ D ⊂ U`.

## 0. Cocycles

For a finitely generated subgroup `H` of `G` let `Z(H)` be the set of all `c : H → D` with `c(gh) = c(g) + g·c(h)`. It is a right vector space over `D`. A cocycle is determined by its values on generators of `H`, and `c(x⁻¹) = -x⁻¹c(x)`.

> **(0)** *If `H` is infinite, then `dim_D Z(H) = b(H) + 1`, where `b(H)` is the first L2-Betti number.*

*Proof.* Let `h_1, ..., h_d` generate `H`. Then `Z(H)` is the space of all `(c(h_1), ..., c(h_d)) ∈ D^d` that satisfy one linear equation for each relation of `H`; the coefficients are in `ZH` (Fox derivatives) and stand on the left. Over the skew field `D` all these equations follow from `ρ` independent ones, and `dim_D Z(H) = d - ρ`. The same `ρ` equations describe the cocycles with values in `U`. After an invertible change of coordinates over `D` they say that `ρ` coordinates are 0, so the cocycles with values in `U` form a module isomorphic to `U^{d-ρ}`, of dimension `d - ρ`. On the other hand this dimension is `b(H) + 1` for infinite `H` (Peterson and Thom, arXiv:0708.4327, Theorem 2.2 and the remark after it; the cocycles `g ↦ (g-1)ξ` have dimension 1). ∎

For a finite set `A ⊂ H` let `r_H(A)` be the dimension of the image of `Z(H)` in `D^A`, `c ↦ (c(x))_{x ∈ A}`, and `r = r_G`. If `A ⊂ H`, then `r_H(A) ≥ r(A)`, because cocycles of `G` can be restricted to `H`.

## 1. Theorem 1

*The matroid.* The maps `e_x : Z(G) → D`, `c ↦ c(x)`, are elements of the dual space of `Z(G)`, a left vector space over `D`, and `r(A)` is the dimension of the span of the `e_x` with `x ∈ A`. So `r` is the rank function of a matroid. Since `X` generates `G`, `r(X) = dim Z(G) = b + 1`. The cocycle `g ↦ g - 1` is not 0 at any `x ≠ 1`, so there are no loops.

*Part 2.* Let `G_1 = ⟨X_1⟩` and `G_2 = ⟨X_2⟩`. If `G = G_1 * G_2`, then cocycles on `G_1` and `G_2` can be prescribed separately and extend to `G`. So `Z(G) = Z(G_1) ⊕ Z(G_2)`, and `r(X) = r(X_1) + r(X_2)`. (Also `r_{G_i}(A) = r(A)` for `A ⊂ X_i`, so one can continue in the factors. This gives the statement about the connected components.)

Now let `r(X) = r(X_1) + r(X_2)`. The image of `Z(G)` in `D^X` lies in the direct sum of its images in `D^{X_1}` and `D^{X_2}`, and it has the same dimension. So it is equal to the direct sum. We apply this to the cocycle `g ↦ g - 1`: there is a `c ∈ Z(G)` with

`c(g) = g - 1` for `g ∈ G_1`, and `c(h) = 0` for `h ∈ G_2`.

(This holds for the generators, so also for the subgroups.) We call a product of nontrivial elements, alternately from `G_1` and `G_2`, an alternating word. Suppose that `G` is not `G_1 * G_2`. Then some nonempty alternating word has the value 1 in `G`; let `w` be a shortest one. It has at least two factors.

*The first and the last factor of `w` are in different groups.* Otherwise we conjugate with the last factor and join it to the first one. If their product is not 1, this gives a shorter alternating word with value 1. If it is 1, we remove both and get a shorter alternating word with value 1, too, and it is not empty.

So after a cyclic shift `w = h_1g_1h_2g_2...h_mg_m` with `h_j ∈ G_2` and `g_j ∈ G_1`. Let `p_j = h_1g_1...h_{j-1}g_{j-1}h_j`. Then in `ZG`

`0 = c(1) = c(w) = Σ_j p_j(g_j - 1) = Σ_j (p_jg_j - p_j)`.

So `p_1 = p_ig_i` for some `i`, and `i ≠ 1` because `g_1 ≠ 1`. But then `g_1h_2g_2...h_ig_i = p_1⁻¹p_ig_i = 1` is a nonempty alternating word that is shorter than `w`. This is a contradiction.

This proof holds for every nontrivial finitely generated subgroup `H` in the place of `G`, with the same `D`, and any finite generating set of `H` without 1 and without pairs `x, x⁻¹`.

*Part 1.* We use induction on `|A|`. For `|A| = 1` it is clear, because `G` is torsion-free. Let `A = {x} ∪ A'` be independent, `A'` nonempty, and `H = ⟨A⟩`. Then `|A| ≥ r_H(A) ≥ r(A) = |A|`, and so `r_H(A) = |A| = r_H({x}) + r_H(A')`. By part 2 for `H`, `H = ⟨x⟩ * ⟨A'⟩`. And `A'` is independent, so by induction it is a basis of a free group. This also holds for `H` and `r_H` in the place of `G` and `r`. ∎

## 2. Theorem 2

If `n = b + 1`, then `X` is independent, so it is a basis of a free group, and `Y` is a tree. Let `n ≥ b + 2`. Let `B ⊂ X` be a maximal independent set, `y ∈ X \ B`, `T = B ∪ {y}` and `H = ⟨T⟩`. Balls in `H` for `T` lie in balls in `G` for `S`, so `v(G,S) ≥ v(H,T)`. Now `b + 1 = r(B) ≤ r_H(T) ≤ b + 2`.

*If `r_H(T) = b + 2`*, then `T` is a basis of a free group of rank `b + 2`, and `v(H,T) = 2b + 3`. Since `(b+3)² > b² + 6b + 1`, this is more than the theorem claims.

*Let `r_H(T) = b + 1`.* Then the matroid `r_H` on `T` contains exactly one circuit `C`, that is, a minimal set that is not independent. Let `|C| = t + 1`. There are no loops, so `t ≥ 1`. Let `m = b + 1 - t`, the number of the other elements. From `b + 1 = r_H(T) ≤ r_H(C) + r_H(T \ C) ≤ t + m = b + 1` we see that `T \ C` is independent and that `T` is separated into `C` and `T \ C`. So by Section 1 `H = L * F`, where `L = ⟨C⟩`, and `F` is free with the basis `T \ C`. (For `m = 0` let `F` be trivial.) Every proper subset of `C` is a basis of a free group.

For a group with a finite generating set let `P(x)` be the sum of `x^{|g|}` over its elements `g`, where `|g|` is the word length, and `Q(x) = 1 - 1/P(x)`. We claim that, where `P_L(x)` converges and `0 < x < 1`,

> **(1)** `P_L(x) ≥ (1 + (1+2/t)x) / (1 - (1+2t-2/t)x)`, *and so* `Q_L(x) ≥ 2(t+1)x / (1 + (1+2/t)x)`.

For `t ≥ 2` this is the estimate of Fujiwara, Kim and Tanaka for Magnus markings (arXiv:2607.17444, Section 3, "Expansion estimate for Magnus markings"): a Magnus marking is a generating set of which every proper subset is a basis of a free group. (They also need `C ∩ C⁻¹ = ∅`, and this is true here.) It also follows from (3) in Section 4, applied to `L` and `C`: there `τ = (t+1)/t`, so with `θ = 1 + 2t - 2/t` the ball of radius `k + 1` has at least `θ` times as many elements as the ball of radius `k`, plus `2(t+1)/t`, and the sphere of radius `k ≥ 1` has at least `2(t+1)θ^{k-1}`. For `t = 1` let `C = {x_1, x_2}`. By a theorem of Kemperman (*On complexes in a semigroup*, 1956) `|KM| ≥ |K| + |M| - 1` for finite nonempty subsets of a torsion-free group. The ball of radius 1 has 5 elements, so the ball of radius `k` has at least `4k + 1`, and

`P_L(x) = (1-x) Σ_k |ball of radius k| x^k ≥ (1-x) Σ_k (4k+1)x^k = (1+3x)/(1-x)`,

which is (1) for `t = 1`.

Let `ρ = 1/v(H,T) ≤ 1` be the radius of convergence of `P_H`, and `0 < x < ρ`. For free products with the union of the generating sets `1/P_H = 1/P_L + 1/P_F - 1`, so `Q_L(x) + Q_F(x) = Q_H(x) < 1`. And `P_F(x) = (1+x)/(1-(2m-1)x)`, so `Q_F(x) = 2mx/(1+x)`. Hence `f_t(x) < 1`, where

`f_t(x) = 2(t+1)x/(1+(1+2/t)x) + 2(b+1-t)x/(1+x)`.

A direct calculation gives

`f_t(x) - f_1(x) = 4(t-1)x²(1-x) / (t(1+x)(1+3x)(1+(1+2/t)x)) ≥ 0`.

So `f_1(x) < 1` for all `x < ρ`. The function `f_1(x) = 4x/(1+3x) + 2bx/(1+x)` is increasing, and `f_1(x) = 1` means `(6b+1)x² + 2bx - 1 = 0`, so `1/x = b + √(b²+6b+1)`. We call this number `ω`. So `v(H,T) = 1/ρ ≥ ω`.

*Equality.* For `Z` with the generators `a, a²` the ball of radius `k` has exactly `4k + 1` elements. So for the free group of rank `b + 1` with `a_1, a_1², a_2, ..., a_{b+1}` we have `Q = f_1`, and the growth rate is `ω`.

Conversely let `v(G,S) = ω`. Then for every choice of `B` and `y` we have `v(H,T) = ω`, `ρ = 1/ω < 1` and `r_H(T) = b + 1`. If `t ≥ 2`, then `f_1(ρ) < f_t(ρ) ≤ 1`, so `ρ < 1/ω`, which is impossible. So `t = 1` and `m = b ≥ 1`. Since the numbers of elements of the spheres are submultiplicative, `P_H(x) → ∞` for `x → ρ`. So `Q_L(x)` tends to `1 - Q_F(ρ) < 1`, and `P_L(ρ)` is finite. So `Q_L(ρ) + Q_F(ρ) = 1 = f_1(ρ)` and `Q_L(ρ) = 4ρ/(1+3ρ)`. So at `x = ρ` there is equality in the estimate of `P_L`, and all balls of `L` have exactly `4k + 1` elements. A group of linear growth has an infinite cyclic subgroup of finite index, and if it is torsion-free, it is itself infinite cyclic. For generators `p > q ≥ 1` of `Z` the balls have `2pk + O(1)` elements. So `p = 2` and `q = 1`: up to inverses `C = {u, u²}` for some `u`.

So every `y ∈ X \ B` forms such a pair with an element `z ∈ B`. Suppose that `X \ B` contains two elements `y ≠ y'`, with partners `z` and `z'`.

- *`z ≠ z'`.* Let `u` and `u'` be the generators of `⟨y, z⟩` and `⟨y', z'⟩`; each is one of the two elements of its pair, up to inverses. If we replace `z, z'` in `B` by `u, u'`, we get an independent set again, because `y, z` have the same rank 1 together, and so do `y', z'`. So the subgroup generated by `B ∪ {y, y'}` is free of rank `b + 1`, and for this generating set `Q(x) = 8x/(1+3x) + 2(b-1)x/(1+x) = f_1(x) + 2x(1-x)/((1+x)(1+3x))`. So its growth rate is larger than `ω`. This is impossible.
- *`z = z'`.* Then `y` and `z` generate a cyclic group and have rank 1 together, so `B' = (B \ {z}) ∪ {y}` is a maximal independent set, too, and `y'` has a partner in `B'`. This can only be `y`, because `r({y, y'}) = 1`. So each two of `y, y', z` form a pair `{u, u²}`, up to inverses. This is impossible. For of each two of them one is the square of the other or of its inverse, so in a suitable order the three elements are `p, p^{±2}, p^{±4}`. But neither of `p` and `p^{±4}` is the square of the other or of its inverse, because `p` has infinite order.

So `X = T` and `G = H`, and with `u` in the place of the pair `C` we get a basis `a_1 = u, a_2, ..., a_{b+1}` as claimed. ∎

## 3. Theorem 3

Let `τ` be the maximum of `|A|/r(A)` over all nonempty `A ⊂ X`. For a finite nonempty `K ⊂ G` let `e(K)` be the number of edges of `Y` with both ends in `K`.

> **(2)** `e(K) ≤ τ(|K| - 1)`. *So at least `2(n - τ)|K| + 2τ` edges leave `K`.*

*Proof.* By Edmonds' theorem on the matroid polytope (*Submodular functions, matroids, and certain polyhedra*, 1970) the vectors `(q_x) ∈ R^X` with `q_x ≥ 0` and `Σ_{x ∈ A} q_x ≤ r(A)` for all `A` are the convex combinations of the indicator vectors of independent sets. The constant vector `1/τ` is one of them. So there is a random independent set `I` that contains each `x ∈ X` with probability `1/τ`. By Theorem 1 the edges `{g, gx}` with `x ∈ I` form a forest. So at most `|K| - 1` of them have both ends in `K`. The expectation gives `e(K)/τ ≤ |K| - 1`. And `2n|K| - 2e(K)` edges leave `K`. ∎

Let `R = b + 1 = r(X)`. For nonempty `A ⊂ X` let `a = |A|` and `ρ = r(A)`. Since `R ≤ ρ + (n - a)`,

`n - a/ρ = (n - a) + a(1 - 1/ρ) ≥ (R - ρ) + a(1 - 1/ρ)`.

We look for the sets `A` with `n - a/ρ < b + 1/2 = R - 1/2`.

- *`ρ = 1`.* Then `n - a/ρ = n - a ≥ R - 1`. So `n - a = R - 1 = b`, and `r(X) = r(A) + (n - a)`.
- *`ρ ≥ 2` and `a ≥ ρ + 1`.* Then `n - a/ρ ≥ R - ρ + (ρ+1)(ρ-1)/ρ = R - 1/ρ ≥ R - 1/2`. This is impossible.
- *`ρ ≥ 2` and `a = ρ`.* Then `n - a/ρ = n - 1`, so `n = R`, and `X` is independent.

So if `n - τ ≥ b + 1/2`, then `h_S(G) ≥ 2b + 1` by (2). Otherwise `X` consists of a nonempty set `A_0` of rank 1 and `b` elements `y_1, ..., y_b`, with `r(X) = r(A_0) + b`. (If `X` is independent, take for `A_0` a set with one element.) So `{y_1, ..., y_b}` is independent, and `X` is separated into `A_0` and this set. By Theorem 1 `G = A * F`, where `A = ⟨A_0⟩` and `F` is free with the basis `y_1, ..., y_b`. By (0) and `Z(G) = Z(A) ⊕ Z(F)` we get `b + 1 = b(A) + 1 + b`, so `b(A) = 0`.

*The formula in case 2.* Let `ι` be the infimum of `(|∂P| - 2)/|P|`. Let `K ⊂ G` be finite and nonempty. It is the disjoint union of its nonempty intersections with cosets `gA`; let these be `g_1P_1, ..., g_kP_k` with `P_j ⊂ A`. If one contracts all cosets of `A`, the Cayley graph becomes a tree whose edges are the edges that belong to the `y_i`. So at most `k - 1` of these edges have both ends in `K`. The number of edges that leave `K` is therefore at least

`Σ_j |∂P_j| + 2b|K| - 2(k-1) > Σ_j (|∂P_j| - 2) + 2b|K| ≥ (2b + ι)|K|`.

Conversely let `P ⊂ A` be finite and nonempty, `p ∈ P`, and let `K` be the union of `g_1P, ..., g_kP` with `g_1 = 1` and `g_{j+1} = g_j p y_1 p⁻¹`. The edge from `g_jp` to `g_{j+1}p = g_jpy_1` joins the `j`-th set to the next one. In the tree above these edges form a path `y_1y_1...y_1` without backtracking, so the cosets are different. So exactly `k - 1` edges that belong to the `y_i` have both ends in `K`, and `k|∂P| + 2bk|P| - 2(k-1)` edges leave `K`. For `k → ∞` the quotient by `|K| = k|P|` tends to `2b + (|∂P| - 2)/|P|`. ∎

*Sharpness of `2b + 1`.* Let `G` be free with the basis `a_1, ..., a_{b+1}` and `X = {a_1, a_2, a_1a_2, a_3, ..., a_{b+1}}`. In the subgroup generated by `a_1, a_2` every element lies in three triangles, and the triangles form a tree. So there are connected finite sets `K` of `2k + 1` elements that consist of `k` triangles and have `3k` edges inside. The number of edges that leave `K` is `2(b+2)(2k+1) - 6k`, and divided by `2k + 1` it tends to `2(b+2) - 3 = 2b + 1`. On the other hand no two elements of `X` commute, and a group `A` with `b(A) = 0` in a free group is cyclic. So in case 2 the set `S_A` would contain only one pair, and `X` would have `b + 1` elements. So `S` is not as in case 2, and `h_S(G) = 2b + 1`. ∎

## 4. Neighbours in the place of edges

Let `∂_VK` be the set of all elements outside of `K` that are joined to `K` by an edge.

> **(3)** *If `τ ≤ 3/2`, then `|∂_VK| ≥ 2(n - τ)|K| + 2τ` for every finite nonempty `K ⊂ G`, and so `v(G,S) ≥ 1 + 2(n - τ)`.*

*Proof.* For `v ∈ ∂_VK` let `k_v` be the number of edges from `v` to `K`, and let `W` be the set of all `v` with `k_v ≥ 2`. By (2) for `K ∪ W`

`e(K) + Σ_{v ∈ W} k_v ≤ e(K ∪ W) ≤ τ(|K| + |W| - 1)`, so `e(K) ≤ τ(|K| - 1) - Σ_{v ∈ W} (k_v - τ)`.

Now `|∂_VK| = 2n|K| - 2e(K) - Σ_{v ∈ W} (k_v - 1) ≥ 2n|K| - 2τ(|K| - 1) + Σ_{v ∈ W} (k_v + 1 - 2τ)`, and `k_v + 1 - 2τ ≥ 3 - 2τ ≥ 0`. For balls `K` this gives the growth rate. ∎

If `X` is a circuit with `t + 1 ≥ 3` elements, then `τ = (t+1)/t ≤ 3/2`, and (3) is the estimate of Fujiwara, Kim and Tanaka.

## 5. The corollaries

*Corollary 1.* Let `G ≅ A * F_b` with `A` nontrivial and `b(A) = 0`. The group `A` is finitely generated, because it is a quotient of `G`. For a generating set `S_A` of `A` and the corresponding `S`, the formula gives `h_S(G) ≤ 2b + h_{S_A}(A)`. So `h(G) ≤ 2b + h(A)`, and `h(A) = 0` implies `h(G) = 2b`.

Now let `h(G) = 2b`. For every `ε` with `0 < ε < 1` there is an `S` with `h_S(G) < 2b + ε`. By Theorem 3 it is as in case 2. So `G = A * F` with `b(A) = 0`, and there is a finite `P ⊂ A` with `|∂P| < 2 + ε|P|`. The group `A` is not a free product of two nontrivial groups, because these are infinite and their free product has first L2-Betti number at least 1. So by the uniqueness of the decomposition into free factors `A` does not depend on `ε`, up to isomorphism. If `A` is infinite cyclic, `h(A) = 0`. If not, then `S_A` contains at least two pairs, and since `A` is torsion-free, at least two edges of each pair leave `P`. So `|∂P| ≥ 4`, `|P| > 2/ε`, and `|∂P|/|P| < 2ε`. For `ε → 0` we get `h(A) = 0`. ∎

*Corollary 2.* Let `G` be not a free product. Then by Theorem 1 `X` has no separation. So there is no `x` with `r(X \ {x}) = R - 1` (here we use `R ≥ 2`), and `n ≥ R + 1`. Let `A`, `a`, `ρ` be as in Section 3.

- *`ρ = R`.* If `a = R`, then `n - a/ρ = n - 1 ≥ R`. If `a ≥ R + 1`, then `n - a/ρ ≥ a(1 - 1/R) ≥ (R+1)(R-1)/R = R - 1/R`.
- *`ρ < R`.* If `n - a = R - ρ`, then `r(X \ {x}) = R - 1` for all `x` outside of `A`. So `n - a ≥ R - ρ + 1`, and `n - a/ρ ≥ R - ρ + 1 + a(1 - 1/ρ) ≥ R - ρ + 1 + (ρ - 1) = R`.

So `n - τ ≥ R - 1/R`, and by (2) `h_S(G) ≥ 2R - 2/R = 2b + 2 - 2/(b+1)`. If `τ ≤ 3/2`, then (3) gives in the same way `v(G,S) ≥ 2b + 3 - 2/(b+1)`.

For a surface group of genus `g ≥ 2` we have `b = 2g - 2`, and it has one end. The Cayley graph for the standard generators is the tessellation of the hyperbolic plane by `4g`-gons, of which `4g` meet at every vertex. By Häggström, Jonasson and Lyons (*Explicit isoperimetric constants and phase transitions in the random-cluster model*, arXiv:math/0008191, Theorem 4.1) the constant for `d'`-gons, `d` at every vertex, is `(d-2)√(1 - 4/((d-2)(d'-2)))`. For `d = d' = 4g` this is `√((4g-2)² - 4) = 4√(g(g-1))`. ∎
