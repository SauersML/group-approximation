---
rg: 2
id: tree-walks-relax-slower-than-n-to-three-halves-proof
kind: route
title: "The test function is a length of paths in the tree in which each node counts by the number of leaves below it on every scale; each further scale lowers the energy by a constant factor, so the relaxation time gains a power of n"
target: tree-walks-relax-slower-than-n-to-three-halves
requires: []
---

`C, c > 0` are absolute constants that may change from line to line. "Tree" is a finite rooted binary tree: every node has 0 or 2 children. `|τ|` is the number of leaves of `τ`, `|x|` the depth of a node `x`. `τ∘τ'` is the tree whose root has the two branches `τ, τ'`; `•` is the one-leaf tree. A function `ψ` of trees is *symmetric* if it does not change when the two children of a node are exchanged. All our functions of trees are symmetric, so it does not matter whether trees are drawn in the plane or not.

## 0. The two walks and their energy

**Exchange moves.** Take an inner edge of an unrooted binary tree with `N` labelled leaves. Four branches `A, B, C, D` hang at it, split as `AB|CD`. The two exchange moves replace this edge by one with the split `AC|BD` or `AD|BC`. All other edges, seen as splits of the leaf set, stay.

**Aldous's chain on n-cladograms.** Count the root as one more leaf; so `N = n+1`. Let `e` be an inner edge with lower end `v`, children branches `a, b` of `v`, and let `s` be the sibling branch of `v`. The new tree `((a,s),b)` arises in exactly three ways: cut `a` and glue it to `s`; cut `s` and glue it to `a`; cut `b` and glue it to the edge above the upper end of `e`. Each has probability `1/(2n-2) · 1/4`. (The edge above the root counts as a neighbour of `e`, though it is never cut. If `v` hangs directly below the root node, the third way uses it.) Different inner edges give different new trees. So every exchange move has the probability `p = 3/(8(n-1))`, and the uniform law is stationary.

**The triangulation walk** on an `N`-gon. The dual tree of a triangulation is a plane binary tree whose `N` leaves are the sides of the polygon. A flip of a diagonal is one of the two exchange moves at the corresponding inner edge (the one that keeps the cyclic order). Each has the probability `p = 1/(N-3)`.

For a function `f` on the states let `E(f) = 1/2 · mean over the uniform state T of Σ_{T'} (f(T')-f(T))^2`, where `T'` runs over the states that one move makes from `T`. The Dirichlet form of the chain is `p E(f)`. Hence the relaxation time is at least `Var(f)/(p E(f))` for every non-constant `f`. (With a holding probability it is larger.)

## 1. Path functions

Let `T` be uniform on the leaf-labelled trees with `N = m+2` leaves. Look at the path from leaf 1 to leaf 2. It has `k >= 1` inner vertices; at the `a`-th one a side branch `τ_a` hangs, a rooted tree. For `ψ >= 0` symmetric let

`Y_ψ(T) = Σ_{a=1}^k ψ(τ_a)`. For `ψ = 1` this is `k`.

**The law q.** `q` is the law of the critical Galton–Watson tree: each node has 0 or 2 children, with probability 1/2 each. So `q(•)=1/2`, `q(τ∘τ') = 1/2 q(τ)q(τ')` for plane trees, `q(τ) = 2^{1-2|τ|}`, and given `|τ|` the tree is uniform. The generating function of `|τ|` under `q` is `Σ_s q(|τ|=s) z^s = 1-√(1-z)`, so `q(|τ| >= s) <= C s^{-1/2}`.

**Lemma 1.** For `F >= 0` or bounded, with independent `q`-trees `τ, τ'`, and with `Z = (1/2)(3/2)…(m-1/2)/m!`, `c m^{-1/2} <= Z <= C m^{-1/2}`:

(a) `mean Σ_a F(τ_a) = (1/Z) mean[F(τ); |τ| <= m]`,
(b) `mean Σ_{a<k} F(τ_a, τ_{a+1}) = (1/Z) mean[F(τ,τ'); |τ|+|τ'| <= m]`,
(c) `mean Σ_{a≠b} F(τ_a, τ_b) = (1/Z) mean[F(τ,τ') w(m-|τ|-|τ'|); |τ|+|τ'| <= m]`, `w(r) = 2 (3/2)(5/2)…(r+1/2)/r!`,
(d) `P(k = j) <= C m^{-1/2}` for every `j`.

*Proof.* The labelled trees with given side branches are the sequences of rooted labelled trees on a division of the `m` other labels. Their exponential generating function is `1-√(1-2x)`; with `x = z/2` this is the generating function of `q`. (Every rooted labelled tree with `s` leaves has the same number `2^{s-1}` of plane drawings, so given its size the branch is a `q`-tree given its size.) So `(τ_1,…,τ_k)` has the weight `Π q(τ_a)` on the set `Σ|τ_a| = m`, all `k`. With `t(z) = 1-√(1-z)`: the total weight is the coefficient of `z^m` in `Σ_k t^k = 1/(1-t) = (1-z)^{-1/2}` (the term `k=0` is only at `m=0`), which is `Z`. In (a) and (b) one or two branches are taken out and the others are summed: `Σ_k k t^{k-1} = Σ_k (k-1) t^{k-2} = (1-t)^{-2} = 1/(1-z)`, and all its coefficients are 1. In (c): `Σ_k k(k-1)t^{k-2} = 2(1-t)^{-3} = 2(1-z)^{-3/2}`. (d): `P(k=j) = P(|τ_1|+…+|τ_j| = m)/Z`, and this probability is `<= C/m` for all `j` by (1) below. ∎

*A local bound.* Let `S_j` be the sum of the sizes of `j` independent `q`-trees. By the usual coding of forests by a simple walk, `P(S_j = s) = (j/(2s-j)) P(simple walk is at -j at time 2s-j)`, `1 <= j <= s`. With `u = 2s-j >= s` this is `<= C j u^{-3/2} e^{-cj²/u} <= C/u`. So

**(1)** `P(S_j = s) <= C/s` for all `j`.

**Lemma 2 (energy).** For a symmetric `ψ` put `δ_ψ(τ,τ') = ψ(τ)+ψ(τ')-ψ(τ∘τ')`,

`M(ψ) = mean δ_ψ(τ,τ')²`, `I(ψ) = 1/2 mean Σ_{τ'} (ψ(τ')-ψ(τ))²`,

where `τ, τ'` in `M` are independent `q`-trees, and in `I` the tree `τ` is a `q`-tree and `τ'` runs over the results of the two exchange moves at each pair (node `v`, inner child of `v`) of `τ`. Then `E(Y_ψ) <= (M(ψ)+I(ψ))/Z <= C√m (M(ψ)+I(ψ))`.

*Proof.* Inner edges of `T` are of three kinds. (i) An edge between neighbours `a, a+1` on the path. Its four branches are the two ends of the path, `τ_a` and `τ_{a+1}`. One move exchanges `τ_a` and `τ_{a+1}` and does not change `Y`; the other makes one side branch `τ_a∘τ_{a+1}` and changes `Y` by `-δ_ψ(τ_a,τ_{a+1})`. (ii) An edge from the path to the root of a side branch with two or more leaves. Its moves are the inverse moves of the second kind in (i). So (i) and (ii) together contribute `mean Σ_{a<k} δ_ψ(τ_a,τ_{a+1})²`, since the uniform law is symmetric. (iii) An edge inside a side branch. Use Lemma 1(b) and (a). ∎

**Lemma 3 (variance).** Let `mean_q ψ = 1`, `mean_q ψ² <= m^{1/4}`. Then `mean (Y_ψ - k)² <= C m^{7/8}`, and `Var(Y_ψ) >= c m` if `m` is large.

*Proof.* Let `φ = ψ-1`. By Lemma 1, `mean(Y-k)² = (1/Z) mean[φ²; |τ|<=m] + (1/Z) mean[φ(τ)φ(τ') w(m-s-s'); s+s'<=m]`, `s=|τ|, s'=|τ'|`. The first term is `<= C m^{1/2+1/4}`. In the second we may replace `w(m-s-s')1{s+s'<=m}` by its difference to `w(m)`, because `mean φ = 0`. We have `0 <= w(m)-w(m-t) <= C min(√m, t/√m)`, since `w(r) <= C√r` for `r>=1` and `w(r+1)-w(r) = w(r)/(2(r+1))`. So the second term is at most `C√m · mean|φ| · mean[|φ| min(√m, s/√m)] <= C √m · m^{1/8} · (mean min(m, s²/m))^{1/2} <= C√m · m^{1/8} · m^{1/4}`. By Lemma 1(d) `k` is not within `c√m` of any fixed number with probability more than 1/2, so `Var(k) >= c m`. And `Var(Y) >= 1/2 Var(k) - mean(Y-k)²`. ∎

**Lemma 4 (the bridge to the walks).** Let `ψ >= 0` be symmetric, `mean_q ψ = 1`, `mean_q ψ² <= m^{1/4}` and `D = M(ψ)+I(ψ)`. If `n` is large, then both walks have relaxation time at least `c n^{3/2}/D`. (Here `m = N-2`.)

*Proof.* For cladograms take `f = Y_ψ`: `Var >= c m`, `E <= C√m D`, `p <= C/n`.

For triangulations let `Y_{xy}(T) = Σψ(side branches)` on the path between the sides `x, y`. Choose first the uniform triangulation `T` and then the pair `x≠y` at random. If all sides get the labels `1..N` in random order and the cyclic order is forgotten, then `T` becomes the uniform labelled tree: each labelled tree comes from the same number of pairs (triangulation, labelling), since it has `2^{N-2}` plane drawings. Flips are some of the exchange moves. So the mean over `x,y` of `E(Y_{xy})` is at most `C√m D`. For the variance fix `x, y` such that at least `N/5` sides lie strictly between them on both arcs, `s` and `s'` of them. Let `d` be the number of triangles between `x` and `y`. A forest of `j` plane trees with `s` leaves in all has the `q`-weight `2^{j-2s}`, so there are `2^{2s-j} P(S_j=s)` of them. So by (1)

`#{T : d = k} <= Σ_{i+j=k} binom(k,i) 2^{2s-i} (C/s) 2^{2s'-j} (C/s') <= C 4^{s+s'}/(s s')`,

while there are at least `c 4^N N^{-3/2}` triangulations. So `P(d=k) <= C N^{-1/2}` for every `k`, and `Var(d) >= c N` for these pairs, which are a positive fraction of all pairs. By Lemma 3 the mean over `x,y` and `T` of `(Y_{xy}-d)²` is `<= C N^{7/8}`. With `Var(U) >= 1/2 Var(W) - Var(U-W)` the mean over `x,y` of `Var_T(Y_{xy})` is at least `cN`. So some pair has `Var_T(Y_{xy}) >= (c√N/D) E(Y_{xy})`. ∎

So everything is reduced to one question about random trees: **how small can `D = M+I` be?** The usual length `ψ = 1` has `M = 1`, `I = 0`. This gives the known order `n^{3/2}`.

## 2. A logarithm, in one line

Let `R = m^{1/4}` and `ψ_*(τ) = √min(|τ|,R)`. This depends on the size only, so `I(ψ_*) = 0`. With `a <= b` for the two truncated sizes, `0 <= √a+√b-√min(a+b,R) <= √a`. So `M(ψ_*) <= mean min(|τ|,|τ'|,R) <= Σ_{s=1}^R C/s <= C log R`, while `mean ψ_* >= c log R`, and `mean ψ_*² <= R`. For `ψ = ψ_*/mean ψ_*` we get `D <= C/log n`. By Lemma 4 **both walks have relaxation time at least `c n^{3/2} log n`.** This is already of larger order than `n^{3/2}`.

## 3. A power of n

**Proposition 5.** There are constants `C, β > 0` such that for every `R >= 2` there is a symmetric `ψ >= 0` with `mean ψ = 1`, `mean ψ² <= R` and `M(ψ)+I(ψ) <= C R^{-β}`.

With `R = m^{1/4}` and Lemma 4 this proves the theorem: **both walks have relaxation time at least `c n^{3/2+ε}`, `ε = β/4 > 0`.** The rest of the page proves the proposition.

### 3.1 Construction

Fix a small `θ in (0,1/4]` and a large integer `K`; the choice is made at the end, first `θ`, then `K`, and "absolute constant" means: not depending on `θ, K, k`. Let `r_k = K^k`. Let `g(t) = 1` for `t <= 1`, `2-t` for `1 <= t <= 2`, `0` for `t >= 2`.

Put `ψ_0 = 1`. If `ψ_{k-1}` is given, define for a tree with two or more leaves its *weight*

`w_{k-1}(τ∘τ') = ψ_{k-1}(τ)+ψ_{k-1}(τ')-ψ_{k-1}(τ∘τ')`,

for a node or leaf `x` of `τ` the height `H_{k-1}(x;τ) = Σ w_{k-1}(τ_u)`, summed over all `u` strictly above `x`, where `τ_u` is the branch of `τ` with root `u`, and

`Ψ_k(τ) = (1/(c_k r_k)) Σ_{leaves x of τ} g(H_{k-1}(x;τ)/r_k)`, `ψ_k = (1-θ)ψ_{k-1}+θΨ_k`, with `c_k` such that `mean Ψ_k = 1`.

So `mean ψ_k = 1`. For `k=1` the weight is 1 and the height is the depth. Let `V_k(τ)` be the number of leaves `x` of `τ` with `H_{k-1}(x;τ) <= 2r_k`.

**(3.1) Weights are positive, and small.** A leaf `x` of `τ` has in `τ∘τ'` the height `H_{k-1}(x;τ)+w_{k-1}(τ∘τ')`. So `Ψ_k(τ)+Ψ_k(τ')-Ψ_k(τ∘τ')` lies between `0` and `w_{k-1}(τ∘τ')(V_k(τ)+V_k(τ'))/(c_k r_k²)`, if `w_{k-1} >= 0`. By induction `w_k >= 0`, and

`w_k(τ∘τ') <= Π_{j=1}^k (1-θ+θ(V_j(τ)+V_j(τ'))/(c_j r_j²))`.

In particular heights never decrease when one goes down the tree, and for `x` in a branch `τ_z` of `τ` we have `H(x;τ) >= H(z;τ)` and `H(x;τ) >= H(x;τ_z)`.

**(3.2) Heights are sums.** Let `σ_1,…,σ_n` be the side branches of the path from the root of `τ` to a node or leaf `z`. The weights telescope: `H_{k}(z;τ) = Σ_i ψ_k(σ_i)+ψ_k(τ_z)-ψ_k(τ)`.

**Many-to-one.** For a `q`-tree, the sum over all nodes `z` at depth `n` of a function of (`σ_1,…,σ_n`, `τ_z`) has as its mean the mean of this function for `n+1` independent `q`-trees, because there are `2^n` places and each is present with probability `2^{-n}`. A node is a leaf with probability 1/2.

### 3.2 Range and moments

Let `p_k(n)` be the supremum over all trees `τ_z` of the probability that `H_{k-1}(z;τ) <= 2r_k`, where `τ` arises from `τ_z` by a path of `n` nodes above `z` with independent `q`-trees `ρ^{(1)},…,ρ^{(n)}` as side branches, `ρ^{(1)}` at the root. (These are numbered from the root down; the side branches `ρ_l` in 3.3 are numbered from below.)

**Lemma 6.** If `K` is larger than an absolute constant, then for all `k >= 1`: (a) `p_k(n) <= e^{-n/r_k}` for `n >= 16r_k`, so `Σ_n p_k(n) <= 18r_k`; (b) `mean V_k <= 9r_k`, `mean V_k² <= C r_k³`; (c) `c_k >= 1/16`; (d) `b_k = mean ψ_k² <= C_2 r_k`.

*Proof.* Induction on `k`. (`b_0 = 1`.) (a) Let `n' = ⌊n/2⌋` and let `z'` be the node of the path at depth `n'`. With probability at least `1-Σ_{j<k} p_j(n')` we have `H_{j-1}(z';τ) > 2r_j` for all `1 <= j <= k-1` (condition on everything below `z'`). Then no leaf below `z'` counts in `Ψ_j(τ)`, `j <= k-1`, and the leaves of `ρ^{(i)}`, `i <= n'`, count in `Ψ_j(τ)` at most as much as in `Ψ_j(ρ^{(i)})`. Since `ψ_{k-1}` is the constant `(1-θ)^{k-1}` plus a positive combination of `Ψ_1,…,Ψ_{k-1}`, we get `ψ_{k-1}(τ) <= Σ_{i<=n'} ψ_{k-1}(ρ^{(i)})`, and by (3.2) `H_{k-1}(z;τ) >= Σ_{n'<i<=n} ψ_{k-1}(ρ^{(i)})`. With `b = b_{k-1} >= 1` we have `mean e^{-ψ_{k-1}/b} <= 1-1/b+1/(2b) <= e^{-1/(2b)}`, so this sum is `<= 2r_k` with probability at most `e^{(2r_k-n/4)/b} <= e^{-n/(8b)} <= e^{-nK/(8C_2r_k)}`. And `n' >= n/3 >= 16r_{k-1}`, so `Σ_{j<k}p_j(n') <= Σ_{i>=1} e^{-nK^i/(3r_k)}`. For large `K` the total is at most `e^{-n/r_k}`.
(b) `mean V_k <= 1/2 Σ_n p_k(n)`. For ordered pairs of different leaves let `z` be the last common ancestor; both leaves then count in the `V_k` of their child branch of `z`. So `mean V_k² <= mean V_k+Σ_n p_k(n)(mean V_k)²`.
(c) `c_j r_j >= 1/2` from the tree `•`, so `ψ_{k-1}(•) <= 2`. By (3.2) a leaf at depth `n` has a height with mean at most `n+2`. So for `n <= r_k/4` it is `<= r_k` with probability at least 1/2, and `c_kr_k >= 1/2 · (r_k/4) · 1/2`.
(d) `mean Ψ_k² <= (16/r_k)² mean V_k²`, and `x²` is convex. ∎

**Exponential weights.** Fix the last level `k_*` that we want to reach. For `0 <= h <= k_*` and `λ > 0` let `A_h(ρ) = λ Σ_{j=h+1}^{k_*} V_j(ρ)/r_j²`, `E_h(ρ) = e^{A_h(ρ)}`. Note `E_{h-1} = E_h · exp(λV_h/r_h²)`.

**Lemma 7.** There are absolute constants `λ_0 > 0`, `K_0`, `C` such that for `λ <= λ_0`, `K >= K_0`:
(a) `mean E_h(ρ)² <= 1+1/(50 r_h)`; (b) `mean[V_k E_k] <= C r_k`, `mean[V_k²E_k] <= C r_k³`; (c) `mean w_k(τ∘τ')² E_k(τ)E_k(τ') <= 2(1-θ)^{2k}` for independent `q`-trees `τ,τ'`, if `λ >= 32θ/(1-θ)`;
(d) with `p̃_k(n)` = supremum over `τ_z` of `mean[Π_{i<=n}E_k(ρ^{(i)}); H_{k-1}(z;τ) <= 2r_k]`: `p̃_k(n) <= C e^{-n/(4r_k)}`.

*Proof.* Let `B(j,h) = r_j^{-1} mean[V_j E_h]`. We show `B(j,h) <= C_6(1+μ)^{max(j-h,0)}` with `μ = C'λ`. First we restrict all means to trees with at most `L` leaves and use induction on `L`; then `L → ∞`. (In the recursion below, the right side then has trees with at most `L-1` leaves only: the two branches of an inner node are smaller than the tree, and the restriction on the side branches above it is dropped.) Write `A_h(ρ) = Σ_x f(x)`, `f(x) = λΣ_{j'>h} r_{j'}^{-2}1{H_{j'-1}(x;ρ) <= 2r_{j'}} <= λ`. Expand `V_j(e^{A_h}-1)` into a sum over `x_1` (counted in `V_j`) and one or more further leaves `x_2,…` with the factors `f`. Let `z` be the last common ancestor of all of them. If `z` is a leaf, all are equal; these terms give at most `2λV_j`. Otherwise `z` has children branches `τ', τ''`, `x_1` in `τ'`, and at least one leaf in `τ''`. Let `J > h` be the smallest index with `H_{J-1}(z;ρ) <= 2r_J`. If there is no such `J`, then `f = 0` below `z` and these terms vanish. Only indices `j' >= J` can contribute to `f` below `z`. So these terms give at most `V_j(τ')E_{J-1}(τ')(E_{J-1}(τ'')-1)`, and we need `H_{j-1}(z;ρ) <= 2r_j` and `H_{J-1}(z;ρ) <= 2r_J`. With many-to-one (`z` is inner with probability 1/2, two choices of `τ'`), `Σ_n min(p_J(n),p_j(n)) <= 18 min(r_J,r_j)` and `e^a-1 <= ae^a`,

`B(j,h) <= 9(1+2λ)+18λ Σ_{J>h} min(r_J,r_j) B(j,J-1) Σ_{j'>=J} r_{j'}^{-1}B(j',J-1)`.

By induction the last sum is at most `3C_6/r_J`. The `J <= j` give at most `54λC_6² (1+μ)^{j-h+1}/μ`, the `J > j` at most `108λC_6²/K`. With `C_6 = 40` and `μ` a large multiple of `λ` the claim follows, if `λ` is small.

(a) `mean(E_h-1) <= λΣ_{j>h}r_j^{-1}B(j,h) <= Cλ/r_h`. Use this for `2λ`. (b) The first is `B(k,k)`. For the second take pairs of leaves as in Lemma 6(b), and give each side branch above their last common ancestor its factor `E_k`, since `A_k(ρ)` is at most the sum over the parts of the tree: `mean[V_k²E_k] <= mean[V_kE_k]+Σ_np̃_k(n)(mean[V_kE_k])²`. (d) By Cauchy–Schwarz `p̃_k(n) <= (mean E_k²)^{n/2}p_k(n)^{1/2} <= e^{n/(100r_k)}p_k(n)^{1/2}`. (c) By (3.1), `c_j >= 1/16` and `1+t <= e^t`, `w_k(τ∘τ')² <= (1-θ)^{2k}exp(λΣ_{j<=k}(V_j(τ)+V_j(τ'))/r_j²)`. So the mean is at most `(1-θ)^{2k}(mean E_0)²`. ∎

From now on `λ = 32θ/(1-θ)`, and `θ` is so small that `2λ <= λ_0`. By (c), `M(ψ_k) = mean w_k(τ∘τ')² <= 2(1-θ)^{2k}`. It remains to bound `I(ψ_k)`.

### 3.3 One move

Let `A,B,G,ρ_1,ρ_2,…` be independent `q`-trees, `σ_1 = (A∘B)∘G`, `σ'_1 = (A∘G)∘B`, `σ_{i+1} = σ_i∘ρ_i`, `σ'_{i+1} = σ'_i∘ρ_i`. Let `Δψ(i) = ψ(σ'_i)-ψ(σ_i)`. By many-to-one

**(3.3)** `I(ψ) = 1/2 Σ_{i>=1} mean Δψ(i)²`.

(The changed node `v` is at depth `i-1`. At a given node there are on average `1/2` inner children, and the two moves at it are the same up to exchanging `A` and `B`.)

Let `ψ = ψ_{k-1}`, `w = w_{k-1}`, `r = r_k`, and `a(i) = |Δψ_{k-1}(i)|`. By (3.2) the height of a leaf `x` is `ψ(•)` plus the sum of `ψ` over its side branches minus `ψ` of the whole tree. So from `σ_i` to `σ'_i` it changes

* for `x in A` by `-Δψ(i)` (the side branches `B, G` only change their order),
* for `x in G` by `w(A∘B)-Δψ(i)` (before `A∘B`, afterwards `A` and `B`),
* for `x in B` by `-w(A∘G)-Δψ(i)`,
* for `x in ρ_l`, `l < i`, by `Δψ(l)-Δψ(i)` (the side branch `σ_l` becomes `σ'_l`).

A leaf matters only if its height is `<= 2r` before or after. Then it is counted in the `V_k` of the part `A,B,G` or `ρ_l` where it lies, by (3.1). And then also the height of `v`, or for `x in ρ_l` the height of the root `u_l` of `σ_{l+1}`, is `<= 2r` before or after; let `χ_0(i)`, `χ_l(i)` be the indicators of these events. With `V̂(i) = V_k(A)+V_k(B)+V_k(G)+Σ_{l<i}V_k(ρ_l)`:

`|ΔΨ_k(i)| <= (16/r²)( a(i)V̂(i)+Γ(i) )`,
`Γ(i) = χ_0(i)( w(A∘B)V_k(G)+w(A∘G)V_k(B) )+Σ_{l<i} a(l)V_k(ρ_l)χ_l(i)`.

Hence `a_k(i) := |Δψ_k(i)| <= a(i)(1-θ+16θV̂(i)/r²)+16θΓ(i)/r²`.

**The weighted energy.** Let `𝐄_k(i) = E_k(A)E_k(B)E_k(G)Π_{l<i}E_k(ρ_l)`, `q_k(i) = e^{i/(8r_k)}`,

`D_k = Σ_{i>=1} q_k(i) mean[a_k(i)² 𝐄_k(i)]`. So `2I(ψ_k) <= D_k`, and `D_0 = 0`.

By the choice of `λ`, `(1-θ+16θV̂(i)/r²)² 𝐄_k(i) <= (1-θ)² 𝐄_{k-1}(i)`: **the first term is absorbed by the weight of the level before.** Since `q_k <= q_{k-1}`, squaring and Cauchy–Schwarz give

**(3.4)** `D_k <= (1-θ)²D_{k-1}+(32θ/r²) D_{k-1}^{1/2} S_1^{1/2}+(16θ/r²)² S_2`,
`S_2 = Σ_i q_k(i) mean[Γ(i)²𝐄_k(i)]`, `S_1 = Σ_i s(i) mean[Γ(i)²𝐄_k(i)]`, `s(i) = q_k(i)²/q_{k-1}(i) <= e^{-i/(16r_{k-1})}`.

**Lemma 8.** With `P = D_{k-1}+(1-θ)^{2(k-1)}`: `S_2 <= C r_k⁴ P` and `S_1 <= C r_k³r_{k-1} P`, `C` absolute.

*Proof.* **The number `a(l)` depends only on `A,B,G,ρ_1,…,ρ_{l-1}`, so it is independent of `ρ_l,ρ_{l+1},…`.** Given everything in `σ_{l+1}`, the mean of `χ_l(i)Π_{l<j<i}E_k(ρ_j)` is at most `2p̃_k(i-l-1)`; the same for `χ_0(i)` with `i-1`. By Lemma 7(d) and `q_k(i) = q_k(l)q_k(i-l)`

`Σ_{i>l} q_k(i)p̃_k(i-l-1) <= C r_k q_k(l)`, `Σ_{i>l} s(i)p̃_k(i-l-1) <= C r_{k-1}s(l)`.

*The terms with w.* `A, B` and `G` are independent. So their part in `S_2` is at most `C r_k · mean[w(A∘B)²E_k(A)E_k(B)] · mean[V_k(G)²E_k(G)] <= C r_k⁴(1-θ)^{2(k-1)}`, by Lemma 7 and `E_k <= E_{k-1}`. In `S_1` the first factor is `C r_{k-1}`.

*The sum over l, equal indices.* In `S_2`: `Σ_l mean[a(l)²𝐄_k(l)] · mean[V_k²E_k] · C r_kq_k(l) <= C r_k⁴D_{k-1}`. In `S_1`: `C r_k³r_{k-1}D_{k-1}`.

*Different indices.* For `l < l'` keep only `χ_{l'}(i)`. Let `X_l = Σ_{j<l} a(j)V_k(ρ_j)`. This part is in `S_2` at most

`C r_k · mean[V_kE_k] · Σ_{l'} q_k(l') mean[a(l')X_{l'}𝐄_k(l')] <= C r_k² D_{k-1}^{1/2}Q^{1/2}`, `Q = Σ_l s(l) mean[X_l²𝐄_k(l)]`,

and in `S_1` at most `C r_kr_{k-1}D_{k-1}^{1/2}Q^{1/2}`, since `s <= 1`. In the same way `Q` itself is bounded: with `mean E_k <= e^{1/(50r_k)}`, so that `Σ_{l>j}s(l)(mean E_k)^{l-j-1} <= C r_{k-1}s(j)`,

`Q <= C r_{k-1}r_k³D_{k-1}+C r_{k-1}r_k Σ_j s(j) mean[a(j)X_j𝐄_k(j)] <= C r_{k-1}r_k³D_{k-1}+C r_{k-1}r_kD_{k-1}^{1/2}Q^{1/2}`.

(Sum first over `l <= n_0`, where all is finite, then let `n_0 → ∞`.) So `Q <= C r_{k-1}r_k³D_{k-1}`. Insert this: the part in `S_2` is at most `C r_k^{7/2}r_{k-1}^{1/2}D_{k-1}`, in `S_1` at most `C r_k^{5/2}r_{k-1}^{3/2}D_{k-1}`. ∎

### 3.4 Conclusion

By (3.4) and Lemma 8, with an absolute constant `C_8`,

`D_k <= (1-θ)²D_{k-1}+C_8(θK^{-1/2}+θ²)(D_{k-1}+(1-θ)^{2(k-1)})`.

Choose `θ` with `C_8θ <= 1/4` (and as small as needed before), then `K` with `C_8K^{-1/2} <= 1/4`. Then `D_k <= (1-θ)D_{k-1}+θ(1-θ)^{2(k-1)}`, and so `D_k <= (1-θ)^{k-2}` for all `k`. Together

`M(ψ_k)+I(ψ_k) <= 2(1-θ)^{2k}+(1-θ)^{k-2} <= C(1-θ)^k = C r_k^{-β}`, `β = log(1/(1-θ))/log K > 0`.

(`k_*` was arbitrary; take `k_* = k`.) By Lemma 6(d) `mean ψ_k² <= C_2r_k`. For given `R` take the largest `k` with `C_2r_k <= R` (for small `R` take `ψ=1`). ∎

### 3.5 At time n^{3/2} the tree has not moved

Start the walk on cladograms in the uniform law, and let `k_t` be the number of inner vertices on the path between leaves 1 and 2 after `t` steps.

**Corollary.** `mean (k_t-k_0)² <= C( t n^{-1/2-ε}+n^{7/8} )`. So for every `ε' < ε` it is `o(n)` for all `t <= n^{3/2+ε'}`, while `Var(k_0) >= c n`.

*Proof.* Take the `ψ` of Proposition 5 for `R = m^{1/4}` and `Y = Y_ψ`. A reversible chain that starts in its stationary law satisfies `mean (Y(T_t)-Y(T_0))² <= 2t p E(Y)`, because `1-x^t <= t(1-x)` for `-1 <= x <= 1`, and `pE(Y) <= C n^{-1/2} D <= C n^{-1/2-ε}` by Lemma 2. By Lemma 3 `mean (Y-k)² <= C n^{7/8}` at time `0` and at time `t`. ∎

All leaves play the same role, so this holds for every pair of leaves. For triangulations the same proof gives the statement for the mean over all pairs of sides.

## 4. Remarks

* *What the test function is.* By (3.1) the length of a node is a product over all scales `r_j` of `1-θ+θ·`(number of leaves at height about `r_j` below it, divided by its typical value). So a path is long where the tree around it is large, on every scale. Most of the noise of the usual length comes from nodes with nothing large below them, and these are nearly removed.
* *Where the power comes from.* A step inside a side branch moves many leaves up or down, but only by the change of the length found in the round before. So each round costs a constant times the old energy, not a constant. And two rounds feel different steps, because their scales are far apart.
* *What is not optimal.* We made no attempt to compute `ε`. The proof gives a very small number.
