---
rg: 2
id: how-fast-a-group-can-make-everybody-rich-proof
kind: route
title: "Hall's theorem; count pairs (place, place behind it) in trees, hyperbolic groups and free products; multiply finite sets of cosets by Folner sets; flows, Schur's test and Cauchy-Schwarz for random walks; virtually free groups that converge to the lamplighter group"
target: how-fast-a-group-can-make-everybody-rich
requires: []
---

`G` is an infinite group with a finite symmetric generating set `S`, `|g|` is the word length, `d(g,h) = |g^{-1}h|`, `B(r) = {b : |b| ≤ r}`, `β(r) = |B(r)|`, `v = lim β(r)^{1/r}`. All sets `F` are finite and not empty.

## 1. The translation and the limit

Let `M` be a natural number. Make a bipartite graph: on one side `M` copies of each place `g` (the receivers), on the other side the places `h` (the coins), and an edge if `d(g,h) ≤ r`. Everybody can have at least `M` coins if and only if there is a matching that covers all receivers. The graph is locally finite, so by Hall's theorem this is the case if and only if each finite set of receivers has enough neighbours. The worst sets contain all `M` copies of each of their places. So the condition is `|F·B(r)| ≥ M|F|` for all `F`, that is, `M ≤ m(r)`. (Coins that are not needed may stay where they are.)

Since `F·B(r+s) = (F·B(r))·B(s)`, we have `m(r+s) ≥ m(r)m(s)`. As `1 ≤ m(r) ≤ β(r)`, the limit `γ` exists and is the supremum of `m(r)^{1/r}`, and `1 ≤ γ ≤ v`. If `G` is amenable, then `m(r) = 1` for all `r` by Følner. If `G` is not amenable, then `m(1) > 1` by Følner, so `γ ≥ m(1) > 1`.

If every generator in `S` has length at most `k` for `S'`, then `B_S(r) ⊂ B_{S'}(kr)`, so `m_S(r) ≤ m_{S'}(kr)` and `γ(G,S) ≤ γ(G,S')^k`.

*Counting.* We use the following several times. Suppose that for each `g ∈ G` there is a set `O(g) ⊂ g·B(r)` with at least `N` elements, and that each `h ∈ G` is in at most `D` of the sets `O(g)`. Then `N|F| ≤ D|F·B(r)|` for all `F`, so `m(r) ≥ N/D`.

## 2. Theorem 1

**Free groups.** Let `O(g)` be the set of all `h = gb` with `|b| = r` and `|h| = |g|+r`. It has at least `(2d-1)^r` elements. Each `h` is in at most one of the sets `O(g)`, since `g` is the beginning of length `|h|-r` of `h`. So `m(r) ≥ (2d-1)^r`. With `F = B(k)` we get `m(r) ≤ β(k+r)/β(k) → (2d-1)^r` for `k → ∞`, if `d ≥ 2`; for `d = 1` both sides are 1.

**Hyperbolic groups.** Let `G` be hyperbolic and not virtually cyclic. By Coornaert (Pacific J. Math. 159 (1993)) there is a `C ≥ 1` with `C^{-1}v^r ≤ β(r) ≤ Cv^r` for all `r ≥ 0`, and `v > 1`. Let `(x|y)_z = ½(d(x,z)+d(y,z)-d(x,y))`. There is an integer `δ ≥ 0`, which depends only on `(G,S)`, with two well-known properties (see Ghys and de la Harpe, *Sur les groupes hyperboliques d'après Mikhael Gromov*, chapter 2, or Bridson and Haefliger, *Metric spaces of non-positive curvature*, chapter III.H):

- (i) if `(x|y)_1 ≥ k` with an integer `k ≥ 0`, `k ≤ |x|, |y|`, then the points at distance `k` from 1 on a geodesic from 1 to `x` and on a geodesic from 1 to `y` have distance at most `δ`;
- (ii) the distance of `z` from a geodesic between `x` and `y` is at most `(x|y)_z + δ`.

Choose an integer `L` with `Cv^{-L} ≤ ½C^{-1}`. Then at least `½C^{-1}v^r` elements `b` have `r-L < |b| ≤ r`. Choose an integer `K` with `Cv^{δ-K} ≤ ¼C^{-1}`. For `g ∈ G` let `O(g)` be the set of all `gb` with `r-L < |b| ≤ r` and `(g^{-1}|b)_1 < K`. If `(g^{-1}|b)_1 ≥ K`, then by (i) `b` has distance at most `|b|-K+δ ≤ r-K+δ` from a fixed point, the one at distance `K` from 1 on a fixed geodesic from 1 to `g^{-1}`. There are at most `Cv^{r-K+δ} ≤ ¼C^{-1}v^r` such elements. So `|O(g)| ≥ ¼C^{-1}v^r` for all `r > K+L`.

Let `h = gb ∈ O(g)`. By left translation `(1|h)_g = (g^{-1}|b)_1 < K`. So by (ii) `g` has distance at most `K+δ` from a point `q` of a fixed geodesic from 1 to `h`, and `r-L-K-δ ≤ d(q,h) ≤ r+K+δ`. We can take for `q` a vertex if we replace `K+δ` by `K+δ+1`. Hence for given `h` there are at most `D = (L+2K+2δ+5)·β(K+δ+1)` such `g`. So `m(r) ≥ v^r/(4CD) ≥ β(r)/(4C²D)` for `r > K+L`. For the finitely many smaller `r` use `m(r) ≥ 1`.

**Free products.** Let `G = A * B` with `A, B` nontrivial, and `S` the union of generating sets of `A` and `B`. Every element has a normal form, a product of nontrivial syllables that are taken from `A` and `B` in turn, and its length is the sum of the lengths of the syllables. Let `N_A(r)` and `N_B(r)` be the numbers of elements of length between 1 and `r` whose first syllable is in `A`, or in `B`. So `β(r) = 1+N_A(r)+N_B(r)`. Multiplying on the left by a generator of `A` one sees that `N_A(r) ≥ N_B(r-1)`; clearly `N_A(r) ≥ N_A(r-1)`; and the same with `A` and `B` exchanged. So both are at least `½(β(r-1)-1)`.

For `g ∈ G` let `O(g)` be the set of all `gb` with `1 ≤ |b| ≤ r` such that the first syllable of `b` is not in the same factor as the last syllable of `g` (for `g = 1` there is no condition). Then the normal form of `gb` is that of `g` followed by that of `b`. So for given `h` the element `g` is a proper beginning of the normal form of `h`, and the rest has length at most `r`; there are at most `r` such beginnings. Hence `m(r) ≥ (β(r-1)-1)/(2r)`, and `γ ≥ v`.

**Rapid decay.** Let `P` be a polynomial such that for every function `f` on `B(r)` the norm of the convolution with `f` on `ℓ²(G)` is at most `P(r)‖f‖_2`. Let `f` be the indicator function of `B(r)`, so its norm is at most `P(r)β(r)^{1/2}`. The function `1_F * f` has the sum `|F|β(r)`, it is supported on `F·B(r)`, and its `ℓ²`-norm is at most `P(r)β(r)^{1/2}|F|^{1/2}`. By Cauchy and Schwarz `|F|²β(r)² ≤ |F·B(r)|·P(r)²β(r)|F|`. So `m(r) ≥ β(r)/P(r)²`, and `γ = v`. ∎

## 3. Theorem 2

Let `A` be a subgroup of `G`. `G` acts from the right on the set `A\G` of cosets `Ag`. Let `m'(r) = inf |T·B(r)|/|T|` over all finite non-empty `T ⊂ A\G`.

*`m(r) ≥ m'(r)` for every subgroup `A`.* Let `F ⊂ G`. For a coset `x` let `f(x) = |F ∩ x|`. For `b ∈ B(r)` the multiplication by `b` maps `F ∩ x` injectively into `F·B(r) ∩ xb`. So `|F·B(r) ∩ y| ≥ max_b f(yb^{-1})` for each coset `y`. For `j ≥ 1` let `T_j = {x : f(x) ≥ j}`. The maximum is at least `j` if and only if `y ∈ T_j·B(r)`. Hence

`|F·B(r)| ≥ Σ_{j≥1} |T_j·B(r)| ≥ m'(r)·Σ_{j≥1} |T_j| = m'(r)|F|`.

*`m(r) ≤ m'(r)` if `A` is amenable.* Let `T ⊂ A\G` be finite and `ε > 0`. Choose for each coset `x` an element `σ(x) ∈ x`. For `x ∈ T` and `b ∈ B(r)` we have `σ(x)b = a·σ(xb)` with an `a ∈ A`; let `E ⊂ A` be the finite set of these elements `a`. By Følner's theorem there is a finite non-empty `Φ ⊂ A` with `|ΦE| ≤ (1+ε)|Φ|`. (If `A` is not finitely generated, use the subgroup generated by `E`.) Let `F = Φ·σ(T)`. Then `|F| = |Φ||T|`, and `F·B(r) ⊂ ΦE·σ(T·B(r))`. So `|F·B(r)| ≤ (1+ε)|Φ|·|T·B(r)|`, and `m(r) ≤ (1+ε)|T·B(r)|/|T|`. ∎

If `A` is normal, then `A\G = G/A`, and `T·B(r)` is the product with the ball of radius `r` of `G/A` for the images of the generators.

With `T = {A}` one sees that `m(r) ≤ |{Ag : |g| ≤ r}|` for every amenable subgroup `A`. We call this the first consequence.

**First example.** Let `G = Z/2 ≀ F_2`, with the generators `x^{±1}, y^{±1}` of `F_2` and `a` (switch the lamp at the place where one is). The group of all settings of the lamps is an amenable normal subgroup, and the quotient is `F_2` with its free generators (and the trivial element as the image of `a`). So `m(r) = 3^r` by Theorem 1.

*Growth.* Let `s_1s_2...s_k` be a reduced word in `x^{±1}, y^{±1}`, and `J ⊂ {1,...,k}`. Walk along this word and switch the lamp after the `i`-th step for each `i ∈ J`. This is a word of length `k+|J|`. Different pairs of a word and a set `J` give different elements, because the end of the walk determines the reduced word, and the places on it are different. So the number of elements of length at most `n` is at least the number of these pairs with `k+|J| ≤ n`, and it grows at least like `z^{-n}`, where `3(z+z²) = 1`, `z > 0`. This gives `z = (√21-3)/6 = 0.2637...` and `v ≥ 1/z = 3.79...`.

**Second example (Le Boudec, arXiv:1507.03452).** Let `T` be the 3-regular tree with a cyclic order of the three edges at each vertex. Let `G` be the group of all automorphisms of `T` that preserve the cyclic order at all but finitely many vertices. Let `o` be a vertex, `A` its stabiliser in `G`, and `e` an edge at `o`. We use three elements of `G`:

- `t` preserves all orders and exchanges the two ends of `e`;
- `q` fixes `o`, preserves all orders, and rotates the three edges at `o`;
- `f` fixes `o` and `e`, exchanges the other two edges at `o`, and preserves the order at all vertices except `o`.

*`G` is generated by `t, q, f`.* The elements that preserve all orders form the group `Γ = ⟨t, q⟩`, which is the free product of `⟨t⟩ = Z/2` and `⟨q⟩ = Z/3`. It is transitive on the vertices and on the edges. Suppose that `g ∈ G` reverses the order at `k ≥ 1` vertices, and let `uo` be one of them, `u ∈ Γ`. The element `ufu^{-1}` reverses the order at `uo` only, and it fixes `uo`. So `g·ufu^{-1}` reverses the order at `k-1` vertices. Now use induction.

*`A` is amenable.* The elements of `A` that preserve the order at all vertices outside the ball of radius `n` around `o` form a group, and they are determined by what they do on the ball of radius `n+1`. So this group is finite, and `A` is the increasing union of these groups for `n = 1, 2, ...`.

*There is no amenable normal subgroup `N ≠ 1`.* Let `N` be an amenable normal subgroup of `G`. It contains no free group of rank 2, so it preserves a vertex, an edge, an end or a line of `T` (Pays and Valette, Enseign. Math. 37 (1991)). If it preserves a vertex, it fixes all vertices, because `G` is transitive on the vertices and `N` is normal; so `N = 1`. If it preserves an edge, it preserves all edges, so it fixes all vertices again. Suppose that it preserves no vertex and no edge. It fixes at most two ends, because three ends determine a vertex. If it fixes no end, then it preserves a line. It acts on this line without a fixed vertex, edge or end, so it acts like the infinite dihedral group and contains two different reflections of the line, so it contains a translation along it, and the line is the only one that `N` preserves. In each case there is a set of one or two ends that is determined by `N`, so `G` preserves it. Then `A` preserves the set of the first edges of the rays from `o` to these ends. This set has one or two elements, but `A` is transitive on the three edges at `o`, a contradiction.

In particular `G` is not amenable, so `γ > 1` for every finite generating set.

*`γ < v` for every finite symmetric generating set `S`.* Suppose that `γ = v = e^λ`. Then `λ > 0`. The coset `Ag` is determined by the vertex `g^{-1}o`. Let `u(n)` be the number of cosets `Ag` whose shortest elements have length `n`. By the first consequence, `u(0)+...+u(r) ≥ m(r) = e^{λr-o(r)}`, and `u(n) ≤ β(n) = e^{λn+o(n)}`. For each `r` there is an `n ≤ r` with `u(n) ≥ m(r)/(r+1) = e^{λr-o(r)}`, and this `n` is at least `r-o(r)`, because `u(n) ≤ e^{λn+o(n)}`. So there are infinitely many `n` with `u(n) ≥ e^{λn-o(n)}`. At most `3·2^{δn}` vertices have distance at most `δn` from `o`. So if `δ > 0` is small, there are also `e^{λn-o(n)}` such cosets with `d(o,go) = d(o,g^{-1}o) ≥ δn`. We consider only these `n` and these cosets.

Let `g = s_1s_2...s_n` be a shortest element of such a coset, and `g_i = s_1...s_i`. Let `C_0` be the largest distance `d(o,so)`, `s ∈ S`, and `L = C_0+2`. The distance `d(o,g_io)` changes by at most `C_0` in each step. For `j = 1,...,N`, `N = ⌊δn/L⌋`, let `i_j` be the first `i` with `d(o,g_io) ≥ Lj`, and let `d_j` be this distance. So `Lj ≤ d_j < Lj+C_0`, and `d_{j+1} ≥ d_j+2`.

For each edge `e'` at `o` let `h_{e'} ∈ G` be the element that fixes everything on the side of `o`, exchanges the two edges behind the other end `w` of `e'`, and preserves the order at all vertices except `w`. Let `C` be the largest length of these three elements. For `i = i_j` choose an edge `e'` at `o` that is not on the way from `o` to `g_i^{-1}o`. Then `h_{e'}` fixes `g_i^{-1}o`, so `k_j = g_ih_{e'}g_i^{-1}` is in `A`. The edge `g_ie'` starts at `g_io` and leads away from `o`. So `k_j` moves only vertices behind `g_iw`; it is trivial on the ball of radius `d_j+1` around `o`, but not on the sphere of radius `d_j+2`.

For `J ⊂ {1,...,N}` insert the letters of `h_{e'}` into the word `s_1...s_n` behind `s_{i_j}`, for each `j ∈ J`. This gives the element `(Π_{j∈J} k_j)·g` of the coset `Ag`, with the product in increasing order, of length at most `n+C|J|`. Different sets `J, J'` give different elements: let `j` be the smallest number that is in only one of them. After cancelling the common factors on the left, one product acts on the sphere of radius `d_j+2` like `k_j`, and the other one acts trivially there.

Let `0 < ε < 1` and take all `J` with `⌊εN⌋` elements. Then

`e^{λ(n+CεN)+o(n)} ≥ β(n+C⌊εN⌋) ≥ e^{λn-o(n)}·binom(N,⌊εN⌋)`.

With `N ≥ δn/L-1` and `n → ∞` this gives `λCε ≥ -ε log ε-(1-ε)log(1-ε)` for every `ε`. But the right side divided by `ε` tends to infinity for `ε → 0`, a contradiction.

*The generators `t, q^{±1}, f`.* Here `γ = √2`. For the upper bound let `d(o,g^{-1}o) = k ≥ 1`. The elements `q^{±1}` and `f` fix `o`, `t` moves `o` to a neighbour, and `t² = 1`. So a shortest word for `g` has at least `k` letters `t` and at least one other letter between two of them, and `|g| ≥ 2k-1`. So `m(r) ≤ |{g^{-1}o : |g| ≤ r}| ≤ 3·2^{(r+1)/2}`. For the lower bound split a finite set `F ⊂ G` into its parts in the cosets `xΓ`: this shows that `m(r)` of `G` is at least `m(r)` of `Γ` with the generators `t, q^{±1}`. By Theorem 1.3 the rate of `Γ` is its growth rate, and this is `√2`, because in a normal form `t` and `q^{±1}` take turns.

On the other hand `v ≥ 1.769`. Consider the products `x = x_1x_2...x_k` with `x_i = tf^{ε_i}q^{η_i}`, `ε_i ∈ {0,1}`, `η_i ∈ {1,-1}`. The vertices `o, x_1o, x_1x_2o, ..., x_1...x_ko` are the vertices of a path without backtracking: `x_1o = to`, and `f^{ε}q^{η}to` is a neighbour of `o` different from `to`. The same holds for the products `x_{i+1}...x_k`, so the vertex `v_i = (x_{i+1}...x_k)^{-1}o` has the distance `k-i` from `o`. The element `x` reverses the order exactly at the vertices `v_i` with `ε_i = 1`. So `x` determines `k` and all `ε_i`. The path then determines `η_1,...,η_{k-1}` one after the other, and finally `x` determines `η_k`. So these products are all different. They have the length at most `2k+ε_1+...+ε_k`, so their number grows at least like `z^{-n}`, where `2(z²+z³) = 1`, `z > 0`. This gives `v ≥ 1/z = 1.769...`. ∎

## 4. Theorem 3

**Part 1.** *`m(r) ≥ ‖P‖^{-2}` for every walk `P` with jumps at most `r`.* Let `F ⊂ G` be finite and not empty, and `f(h) = Σ_{g∈F} P(g,h)`. This is `P*1_F`, so `‖f‖_2 ≤ ‖P‖·|F|^{1/2}`. The sum of all values of `f` is `|F|`, and `f` is 0 outside `F·B(r)`. By Cauchy and Schwarz `|F|² ≤ |F·B(r)|·‖P‖²|F|`. So `|F·B(r)|/|F| ≥ ‖P‖^{-2}`.

*There is a walk with `‖P‖^{-2} ≥ m(r)`.* Let `m = m(r)`. First we divide the coins. There are numbers `K(g,h) ≥ 0`, equal to 0 for `d(g,h) > r`, with `Σ_h K(g,h) = m` for each `g` and `Σ_g K(g,h) ≤ 1` for each `h`: the place `h` gives the part `K(g,h)` of its coin to `g`. For finitely many receivers this follows from the theorem on flows and cuts, because `|F·B(r)| ≥ m|F|` for all `F`. For all receivers take a limit: `G` is countable, all numbers lie in `[0,1]`, and all sums are finite.

Let `P(g,h) = K(g,h)/m`. This is a walk with jumps at most `r`, and `Σ_g P(g,h) ≤ 1/m` for each `h`. For `f ∈ ℓ²(G)` we have `|(Pf)(g)|² ≤ Σ_h P(g,h)|f(h)|²`, since `P(g,·)` is a probability measure. The sum over `g` gives `‖Pf‖² ≤ ‖f‖²/m`. So `‖P‖^{-2} ≥ m`.

**Part 2.** The operator of the simple random walk is self-adjoint, and its norm is `ρ` (Kesten). Its `r`-th power is a walk with jumps at most `r` and has the norm `ρ^r`. By part 1 `m(r) ≥ ρ^{-2r}`.

**Part 3.** For `n ≥ 1` let

`G_n = ⟨a, t | a² = 1, a commutes with t^iat^{-i} for i = 1, ..., n⟩`,

with the generators `a, t^{±1}`. Let `a_i = t^iat^{-i}`. Then `G_n` is the HNN extension of the finite group `⟨a_0,...,a_n⟩ = (Z/2)^{n+1}` with the stable letter `t`, which conjugates the subgroup `⟨a_0,...,a_{n-1}⟩` to `⟨a_1,...,a_n⟩`. So it is virtually free. Both subgroups have index 2, so the tree of this HNN extension is regular of degree 4, and `G_n` is not virtually cyclic. Virtually free groups are hyperbolic. By Theorem 1 `γ(G_n) = v(G_n)`.

The lamplighter group `Λ = Z/2 ≀ Z` is the quotient of `G_n` by the remaining relations "`a` commutes with `t^iat^{-i}`, `i > n`". So `v(G_n) ≥ v(Λ)`, and `v(Λ)` is at least the golden ratio `1.618...`, because the words in `t` and `at` give different elements and have lengths that are sums of 1 and 2. So `γ(G_n) ≥ 1.618...`.

*The spectral radius.* Let `k ≥ 1` and `n ≥ 2k`. Then the kernel of `G_n → Λ` contains no nontrivial element of length at most `2k`. Indeed, let `w` be a word of length at most `2k` that is trivial in `Λ`. The exponents of `t` in `w` have the sum 0, so in both groups `w` is a product of elements `a_i = t^iat^{-i}` with `|i| ≤ k`, and each of them occurs an even number of times, since `w` is trivial in `Λ`. In `G_n` the elements `a_i` and `a_j` commute if `|i-j| ≤ n`. So all these `a_i` commute, and `w = 1` in `G_n`. So the return probability `p_{2k}(1)` is the same in `G_n` and in `Λ`. In every group `ρ ≥ p_{2k}(1)^{1/2k}`. Hence `lim inf ρ(G_n) ≥ p_{2k}^Λ(1)^{1/2k}` for every `k`. For `k → ∞` the right side tends to `ρ(Λ) = 1`, because `Λ` is amenable (Kesten). So `ρ(G_n) → 1`.

*Late riches.* Let `r` and `ε > 0` be given. There is a finite `F ⊂ Λ` with `|F·B(r)| ≤ (1+ε)|F|`. Let `F ⊂ B(k)`. For `n ≥ 2(k+r)` the map `G_n → Λ` is a bijection between the balls of radius `k+r`, so there is a copy `F'` of `F` in `G_n` with `|F'·B(r)| = |F·B(r)|`. So `m(r)` of `G_n` tends to 1 for `n → ∞`. ∎
