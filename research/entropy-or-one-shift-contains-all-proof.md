---
rg: 2
id: entropy-or-one-shift-contains-all-proof
kind: route
title: Exact automata over colourings give one number of letters for all points; a marker set and a list of errors give the number 16m and the case where the supremum is zero
target: entropy-or-one-shift-contains-all
requires:
  - rokhlin-maximality-is-an-exact-pigeonhole-principle
---
Written by AI agents on 16 December 2026.

## Conventions

`X` is a standard Borel space with a free Borel action of the countably infinite group `G`. `E(X)` is the set of ergodic invariant Borel probability measures on `X`, a standard Borel space. Every `ν` in `E(X)` is without atoms, since orbits are infinite. A set is *full* if it is Borel, invariant and has measure 1 for all `ν` in `E(X)`. By the ergodic decomposition it then has measure 1 for every invariant probability measure. Countable intersections of full sets are full. If `N` is a Borel null set for all `ν`, then so is `GN`.

For a Borel map `c: X -> K`, `K` finite, let `ĉ: X -> K^G`, `ĉ(x)(g) = c(g^(-1) x)`. This commutes with `G`, where `(hy)(g) = y(h^(-1) g)`. If one knows `ĉ(x)`, one knows the letters `c(y)` of all points `y = gx` of the orbit, addressed by `g`. If `ĉ` is injective, its image lies in the free part of `K^G`.

*Ergodic decomposition (Farrell, Varadarajan).* If `E(X)` is not empty, there are a full set `X_1` and an invariant Borel map `e: X_1 -> E(X)` with `ν(e = ν) = 1` for all `ν`.

*Krieger's theorem (Seward, arXiv:1405.3604, Theorem 1.1).* If `ν` is ergodic without atoms and its Rokhlin entropy is below `H(p)`, `p` a probability vector, there is a generating partition whose pieces have the measures `p_i`.

Fix a countable algebra `𝒜` of Borel sets that generates the Borel sets of `X`. For every `ν` it is dense in measure. For a partition `α` and a finite `W` in `G` let `α^W(x) = (α(wx))_(w in W)`.

## Part 2: one number of letters for all points

For a finite symmetric set `S` in `G` with `e` in `S`, and `q >= |S|`, let `Col` be the set of all `y` in `{1,...,q}^G` with `y(g) != y(gs)` for all `g` and all `s != e` in `S`.

*Theorem (`rokhlin-maximality-is-an-exact-pigeonhole-principle`; there `K` and `M` are called `B` and `A`, and the ratio of the logarithms can be made as large as one likes).* If `s(G) < infinity`, there are `S`, `q`, finite sets `K`, `M` with `|K| >= 2` and `|M| >= |K|^2`, and a continuous equivariant injective map `M^G x Col -> K^G x Col` over `Col`.

*(a) All alphabets go into `K`, with the same colours.* Restrict the map to `(K^2)^G`. Apply it to both halves of a pair, over the same point of `Col`: this gives `(K^4)^G -> (K^2)^G -> K^G`, and so on. So for every finite set `A` there is a continuous equivariant injective map `F_A: A^G x Col -> K^G x Col` over `Col`.

*(b) Write the colours down as well.* Let `Y` be a free Borel `G`-space with a finite generating partition, so an invariant Borel subset of the free part of some `A^G`. The graph with the edges `y, sy`, `s != e` in `S`, has no loops and degree at most `|S| - 1`. So it has a Borel colouring with `q` colours (Kechris, Solecki, Todorcevic). Let `c(y)(g)` be the colour of `g^(-1) y`. This is an equivariant Borel map `c: Y -> Col`, because `S` is symmetric. Put

    j(y) = (the K-part of F_A(y, c(y)), c(y)),   a point of (K x {1,...,q})^G.

`j` is Borel and equivariant. It is injective, since `j(y)` gives `c(y)` and `F_A(y, c(y))`, hence `y`. As `Y` is free, the image lies in the free part. So `N = q|K|` serves all `Y`.

*(c) Subshifts.* If `Y` is a free subshift, cover it by finitely many clopen sets `U` that are disjoint from `sU` for `s != e` in `S`, and colour greedily. The colouring is clopen, so `j` is continuous and injective on a compact space, and `Y` is conjugate to its image.

*(d) Isomorphism.* For `n >= N`, `F_n` embeds into `F_N` by (b), and `F_N` is an invariant subset of `F_n`. Images of invariant Borel sets under injective equivariant Borel maps are invariant and Borel (Lusin and Souslin). So the bijection that the proof of the Cantor-Bernstein theorem builds from the two maps is Borel and equivariant. ∎

*Corollary 3.* Let `s < infinity` and let `Y` be a free Borel `G`-space. Colour it as in (b); no generating partition is needed, because the colours are read from `Y`. For finite `J`, `(y, x) -> (y, the K-part of F_(K x J)(x, c(y)))` embeds `Y x (K x J)^G` into `Y x K^G` over `Y`. The inclusion goes back, and (d) gives an isomorphism over `Y`. A larger set in place of `K` works as well. Conversely let `F_2 x (K x J)^G` and `F_2 x K^G` be isomorphic. Give the first space the product of the fair measures; it is a Bernoulli shift of base entropy `log(2|K||J|)`. The second space shows a generating partition into `2|K|` pieces. So its Rokhlin entropy is below its base entropy, and `s < infinity` by Seward (arXiv:1501.03367, Theorem 1.10). ∎

The following steps prove the other parts. They do not use Part 2.

## Step 1. The measure as a density

For one given measure this step is in Alpeev and Seward (arXiv:1705.09707).

Let `θ: E(X) -> (0,1)` and `φ: X -> [0,1]` be injective Borel maps. For `ν` in `E(X)` let `r(ν)` be the least `r` with `ν(φ < r) >= θ(ν)`. As `φ` is injective and `ν` has no atoms, `r -> ν(φ < r)` is continuous. So

    T = { x in X_1 : φ(x) < r(e(x)) }

is a Borel set with `ν(T) = θ(ν)` for all `ν`.

Let `c: X_1 -> K` be a Borel map from which one can read off whether `x` is in `T`: `T = {c in K_1}` for some `K_1` in `K`. Then there is a full set on which `ĉ(x)` determines `e(x)`. Namely let `e_K` be the decomposition map of `K^G`. For `ν` in `E(X)` the image `ĉ_*ν` is ergodic, so `e_K(ĉ(x)) = ĉ_*ν` for `ν`-almost all `x`. The set of all `x` with `e_K(ĉ(x)) = ĉ_*(e(x))` is Borel and invariant, so it is full. For such `x` the point `ĉ(x)` determines `ĉ_*ν`, `ν = e(x)`, and `ĉ_*ν(y(1) in K_1) = ν(T) = θ(ν)` determines `ν`.

## Step 2. Writing lists on unused points

**Lemma.** *Let `S` be a Borel set in `X_1`. For `x` in `S` let `σ(x)` be a finite nonempty string of bits, of length `L(x)`, depending on `x` in a Borel way. Suppose that the integral of `L` over `S` is below 1 for every `ν` in `E(X)`. Then there are a Borel map `w: X_1 -> {0,1}^2` and a full set `X_2` such that for `x` in `X_2` the letters of `1_S` and `w` on the orbit of `x` determine `σ` on this orbit.*

Proof. Let `g_1, g_2, ...` be a list of `G`. Let `S^l = {x in S : L(x) >= l}`. We choose for `l = 1, 2, ...` partial injective maps `t_l: S^l -> X_1` with disjoint images, `t_l(x)` in the orbit of `x`.

Let `t_1, ..., t_(l-1)` be chosen, and let `U` be the complement of their images. Go through `k = 1, 2, ...`: in turn `k` let `t_l(x) = g_k x` for all those `x` in `S^l` for which `t_l(x)` is not chosen yet and `g_k x` is in `U` and not used in an earlier turn. In one turn no point is used twice, because `x -> g_k x` is injective.

*Almost no point is left over.* The images of `t_1, ..., t_l` have together at most the measure `ν(S^1) + ... + ν(S^l) <= ∫_S L dν < 1`. So the set `V` of points that are never used in stage `l` or before has positive measure. If the set `Q` of all `x` in `S^l` without `t_l(x)` had positive measure, ergodicity would give a `k` with `ν(Q ∩ g_k^(-1) V) > 0`. But such `x` would have been served in turn `k`. So `ν(Q) = 0`.

Let `X_2` be the set of all `x` such that on the orbit of `x` all `t_l` are defined on all of `S^l`. It is full. Let `w(t_l(x)) = (the l-th bit of σ(x), 1 if L(x) > l and 0 if not)`, and `w = (0,0)` elsewhere.

*Reading.* `S^1 = S` is known. If `S^1, ..., S^l` and `t_1, ..., t_(l-1)` are known on an orbit, then so is `t_l`, by the rule above. Then `w(t_l(x))` gives the `l`-th bit for all `x` in `S^l`, and `S^(l+1)`. ∎

The rule uses only the action and the sets, and not the measure. This is why one map serves all measures.

## Step 3. Finitely many symbols, `s` finite

Let `m > e^s` and `X = F_n`. A point `x` is determined by the letters `x(1)` of all points of its orbit: `x(g) = (g^(-1) x)(1)`. Let `L = ⌈log_2 n⌉`.

A *recipe* is a triple `(α, W, f)`: a partition `α` of `X` into `m` pieces from `𝒜`, a finite `W` in `G`, and a map `f: {1,...,m}^W -> {1,...,n}`. There are countably many. Its *error set* is `R = {x : f(α^W(x)) != x(1)}`.

*Every `ν` in `E(X)` has a recipe with `L ν(R) < 1`.* The Rokhlin entropy of `ν` is at most `log n`, so it is finite, so it is at most `s < log m`. By Krieger's theorem there is a generating partition `β` into `m` pieces. So for some finite `W` and some `f` the map `f(β^W(x))` is `x(1)` outside a set of measure below `1/(2L)`. Take `α` from `𝒜` so close to `β` that `ν(α != β) < 1/(2L|W|)`. Then `α^W = β^W` outside a set of measure below `1/(2L)`, so `ν(R) < 1/L`.

Let `j(ν)` be the first recipe with this property in a fixed list. As `ν -> ν(A)` is Borel for every Borel set `A`, `j` is Borel. For `x` in `X_1` use the recipe `j(e(x))`; this gives Borel maps `α` and `R` on `X_1`. Apply the Lemma with `S = R` and `σ(x)` = the number `x(1)` written with `L` bits. Let

    c = (α, 1_T, 1_R, w),   with values in a set with 16m elements.

`ĉ` is injective on a full set: `ĉ(x)` determines `e(x)` by Step 1, so it determines the recipe. It determines `α` and `R` on the orbit, then by the Lemma `x(1)` for all points of the orbit in `R`, and for the others `x(1) = f(α^W(x))`. The maps `x -> gx` are followed by their addresses `g`, so one gets all `x(g)`.

## Step 4. Any free Borel action, `s = 0`

Now `s = 0`. Then every free ergodic action has Rokhlin entropy 0, also if one does not ask that it is finite (Seward, arXiv:1501.03367, Corollary 7.7). *In short:* let `β_1` be a finite partition whose factor is free (`seward-tucker-drob-free-borel-actions-map-to-2-shift`), let `β_2, β_3, ...` be finite partitions that refine it and generate all together. The factor of `β_k` is free and has finite Rokhlin entropy, so 0; let `γ_k` generate it with `H(γ_k) < ε/2^k`. The join of all `γ_k` generates, and has entropy below `ε`. Let `X` be any free Borel `G`-space and `ψ = (ψ_1, ψ_2, ...): X -> {0,1}^N` an injective Borel map. Let `ε_k > 0` be so small that the sum of `2 ε_k (2k + 5)` is below 1.

*For every `ν` and `k` there are a set `Z` in `𝒜`, a finite `W` and a map `f: {0,1}^W -> {0,1}` with `ν(Z) < ε_k`, and such that `R = {x : f(1_Z^W(x)) != ψ_k(x)}` has `ν(R) < ε_k`.* By Krieger's theorem with `p = (1-t, t)`, `0 < t < ε_k`, there is a generating partition `{Z', X \ Z'}` with `ν(Z') = t`. Approximate as in Step 3.

Let `Z_k, W_k, f_k, R_k` be given by the first such triple in a fixed list. The choice depends on `ν` in a Borel way. Put `S_(2k-1) = Z_k`, `S_(2k) = R_k`, and `S` = the union of all `S_i`. The sum of the `ν(S_i)` is finite, so almost every point lies in finitely many `S_i`. After removing a null set for all `ν`, and the orbits of its points, this holds for all points. For `x` in `S` with `x` in `S_(i_1), ..., S_(i_r)`, `i_1 < ... < i_r`, and in no others, let `σ(x)` be the string: `i_1` times 1, then 0, `i_2` times 1, then 0, and so on. Its length is the sum of the `i_a + 1`. So the integral of the length is the sum of `(i+1) ν(S_i)`, which is at most the sum of `ε_k (2k + 2k + 1)`, below 1. The Lemma applies. Let

    c = (1_T, 1_S, w),   with values in a set with 16 elements.

`ĉ` is injective on a full set: it determines `ν = e(x)`, so all triples; by the Lemma all sets `S_i` on the orbit; so `ψ_k = f_k(1_(Z_k)^(W_k))` off `R_k` and the other bit on `R_k`, for all `k`; so `ψ(y)` for all points `y = gx` of the orbit, and `ψ(x)` determines `x`.

## Step 5. The isomorphisms, and all points

Step 3 gives an embedding `f` of a full subset of `F_n` into the free part of `K^G`, `K` with `16m` elements, and Step 4 an embedding of a full subset of `X` into the free part of `K^G`, `K` with 16 elements.

*Isomorphism on full subsets.* Let `M = 16m` and `n >= M`. A full subset of `F_n` embeds into `F_M` by `f`, and `F_M` is an invariant subset of `F_n`. If a set in `F_M` is null for all invariant measures, then so is its preimage under `f`, since `f` carries invariant measures to invariant measures. The same holds for the inclusion. So one can remove countably many such sets, and as images of injective Borel maps are Borel, the proof of the Cantor-Bernstein theorem gives an isomorphism between full subsets of `F_n` and `F_M`. This proves 3 and 4.

*All points.* Let `X'` be the full set of Step 3 or 4, or the empty set if `E(X)` is empty. `X \ X'` is an invariant Borel set without invariant probability measure. By the theorem announced by Hochman and Seward (reported in arXiv:2109.12486, Theorem 7.1) it embeds into `{0,1}^G`. Use one more letter in `{0,1}`, which is 0 on `X'` and 1 on `X \ X'`. This gives an embedding of `X` into the free part of `K^G`, where `K` has `32m` elements in Step 3 and 32 in Step 4. Now the Cantor-Bernstein argument works without removing anything: `F_n = F_(32m)` for `n >= 32m`.

## Step 6. Parts 1 and 5, and Corollaries 1 and 2

*Part 1.* Let `s = infinity`, `m < n`, and let `f` be an embedding of a full subset of `F_n` into `{1,...,m}^G`. The product `u` of the fair measures on `{1,...,n}` is ergodic, and `u(F_n) = 1`. The `m` sets `{f(x)(1) = i}` are a generating partition for `u`, since `f` is injective. So the Rokhlin entropy of `u` is at most `log m`. By Seward (arXiv:1501.03367, Theorem 1.10) it is `min(log n, s) = log n`. This is a contradiction.

*Part 5.* Let `s > 0`, and let `f` be an embedding of a full subset of `I` into `K^G`, `K` finite. Let `u` be the product of the Lebesgue measures on `[0,1]^G`. It is ergodic, and `u(I) = 1`. As above, `f` gives a generating partition for `u` with at most `|K|` pieces, so the Rokhlin entropy of `u` is at most `log |K|`. But as `s > 0` there is a free ergodic action of positive Rokhlin entropy, so by Seward (arXiv:1501.03367, Theorem 1.12) the Rokhlin entropy of `u` is infinite. This is a contradiction.

*Corollary 1.* If `s = 0`, the first statement is part 4, and the second is false, by the first for `I`. If `s > 0`, the second is part 5, and the first is false, again by `I`.

*Corollary 2.* If `s` is infinite, let `v(X)` be the supremum of the Rokhlin entropies of all `ν` in `E(X)`, and 0 if there is none. An embedding carries ergodic measures to ergodic measures and keeps their entropy, so `v` is monotone. On `F_n` all entropies are at most `log n`, and the fair measure has `log n`. If such a `v` exists, then `F_m` and `F_n` are not isomorphic for `m != n`. If this is so, then `s` is infinite, by Part 2. ∎
