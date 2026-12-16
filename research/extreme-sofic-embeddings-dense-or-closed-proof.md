---
rg: 2
id: extreme-sofic-embeddings-dense-or-closed-proof
kind: route
title: Conjugate one factor by a random permutation of a few spare points, and a union bound over sets of clusters excludes every almost invariant cut
target: extreme-sofic-embeddings-dense-or-closed
requires: []
---

"For almost all `n`" means for a set of `n` in `ω`. `o(1)` is a quantity that tends to 0 along `ω`. The *proportion* of a subset of a finite set is its size divided by the size of the set. For a sofic embedding `Θ` given on finite sets `X_n`, a *cut* of `Θ` is the restriction `Θ_p` of an amplification of `Θ` to subsets `Y_n ⊆ X_n × {1..r_n}` that are invariant up to a proportion `o(1)` and whose proportion does not tend to 0; here `p` is the projection given by the sets `Y_n`. We use two facts of Păunescu, arXiv:1112.2195.

- **(P1)** `[Θ]` is an extreme point if and only if `[Θ_p] = [Θ]` for every cut (Lemma 2.9 there; Lemma 2.12 in the printed version).
- **(P2)** The class of an embedding does not change under amplification, nor if a proportion `o(1)` of the points is changed or left out.

## 1. Proof of Theorem 1

Let `G = A * B` with non-trivial countable sofic groups `A, B`. If both have order 2, then `G` is an infinite dihedral group, which is amenable, and the space is a single point (arXiv:1112.2195, Observation 1.9). So let `A` have at least 3 elements. Choose finite symmetric sets `S_A ⊆ A` and `S_B ⊆ B` such that `S_A` generates a group with at least 3 elements and `S_B` a non-trivial group.

Let `Θ` be a sofic embedding of `G` on finite sets `X = X_n` of size `n'`. Fix permutations of `X` that represent `Θ(g)`, `g ∈ A ∪ B`. They define the *old action* of words in the letters `A ∪ B` on `X`. For a number `K ≥ 20` we construct a sofic embedding `Θ'` of `G` on the same sets that is an extreme point, agrees with `Θ` on `A`, and differs from `Θ` at each element of `B` in a proportion at most `16/K`. An element of `G` that is a product of `m` letters then changes in a proportion at most `16m/K`. So `[Θ'] -> [Θ]` for `K -> ∞`, which proves the theorem.

We use twice: *a connected graph with at least `k` vertices and degrees at most `D`, `D ≥ 2`, can be cut into connected parts with at least `k` and at most `(D + 1)k` vertices.* Take a rooted spanning tree, cut off a lowest branch with at least `k` vertices (it has at most `1 + D(k - 1)` vertices), repeat, and add a last remainder with fewer than `k` vertices to a part next to it.

**(a) Blocks.** Consider the graph on `X` with the arrows `x -> s(x)`, `s ∈ S_A`. Most points lie in components with at least 3 points. Cut these components into connected parts with at least 3 points; the other components stay as they are. The parts are the *A-blocks*. In the same way the arrows of `S_B` give *B-blocks*, most of them with at least 2 points. All blocks have at most `M` points, where `M ≥ 3` depends only on `|S_A|` and `|S_B|`. A block is *small* if it is an A-block with fewer than 3 points or a B-block with fewer than 2. The small blocks contain together `o(1)n'` points.

Let `Γ` be the bipartite graph whose vertices are all blocks and whose edges are the points of `X`: the point `x` joins its A-block to its B-block (multiple edges are allowed). All degrees are at most `M`, and at least 2 at the blocks that are not small.

*Most points lie in components of `Γ` with at least `K` vertices.* Take a point `x` such that for every point `y` near `x` and every word of bounded length (depending on `K`, `M`) in the letters `S_A ∪ S_B` and their inverses, the word fixes `y` if and only if it is trivial in `G`, and such that there is no small block near `x`; most points are like this. Two different points of one A-block near `x` are joined by a word in `S_A`, and this word is not trivial in `A`, since it moves a point; the same holds for B-blocks. So a closed path without backtracking in `Γ` near `x` would give a word whose letters are alternately non-trivial elements of `A` and of `B`, and which fixes a point near `x`. Such a word is not trivial in the free product, a contradiction. So `Γ` is a tree near `x`, with all degrees at least 2, and the component is large.

**(b) Clusters and spare points.** Cut each component of `Γ` with at least `K` vertices into connected *clusters* with at least `K` and at most `(M + 1)K` vertices, and choose a spanning tree in each cluster. Let `N` be the number of clusters. There are at most `2n'` blocks, so `N ≤ 2n'/K`. The A-blocks of one cluster contain together at most `2M²K` points, and so do its B-blocks. So `N ≥ n'/(4M²K)` for almost all `n`.

Take a cluster without small blocks, with `v_A` A-blocks and `v_B` B-blocks, and `v = v_A + v_B ≥ K`. Its tree has `v - 1` edges. Its A-blocks contain at least `3v_A` points, of which more than `3v_A - v = 2v_A - v_B` are not edges of the tree. Its B-blocks contain at least `2v_B` points, of which more than `v_B - v_A` are not edges of the tree. If `v_A ≥ 2v/5`, the first number is at least `v/5`; otherwise the second one is. Since `v/5 ≥ 4`, the cluster has *type A*: at least 4 points of its A-blocks are not edges of its tree, or *type B*: at least 4 points of its B-blocks are not edges of its tree. (If both hold, choose one type.) Choose 4 such points for each cluster without small blocks, and let `P ⊆ X` be the set of all chosen points. No point of `P` is an edge of any tree, since an edge of a tree has both ends in the cluster of this tree. A point can be chosen at most twice, so `(2 - o(1))N ≤ |P| ≤ 4N`.

**(c) Exchange.** Let `σ` be a uniformly random permutation of `P`, extended to `X` by the identity. Let `A` act as before, and let `b ∈ B` act by `σbσ^{-1}`. This defines a homomorphism `Θ'` of the free product `G` into the ultraproduct. It changes the permutation `b` at most at `2|P| ≤ 8N ≤ 16n'/K` points. This is the *new action*.

In the new action the B-blocks `D` are replaced by the sets `σ(D)`, which are connected by the new arrows of `S_B`. The point `x` now joins its A-block to the set `σ(D)` with `σ^{-1}(x) ∈ D`. For `x ∉ P` nothing changes. So all trees are still there.

**(d) It is still a sofic embedding.** Let `w = g_L ... g_1` be a word in letters from `A ∪ B` that is not trivial in `G`.

*Claim.* For a random point `x`, chosen independently of `σ`, the probability that the new action of `w` fixes `x` is `o(1)`.

*Proof.* Let `T` be the set of the letters of `w` and their inverses; let an inverse letter act by the inverse permutation. Call a point *good* if every word of length at most `2L + 2` in `T` that fixes it in the old action is trivial in `G`. Most points are good. Follow the path of `x` under the new action of `w`. A letter from `A` is one old step. A letter `b` from `B` consists of three steps: `σ^{-1}`, the old step `b`, and `σ`. A step `σ^{±1}` at a point outside of `P` does nothing; at a point of `P` we call it a *crossing*. We reveal values of `σ` only when the path needs them. A crossing is *new* if its value is not revealed yet. Given the past, its end point is uniformly distributed on a set of at least `|P| - 2L` points. So for any set of points that depends on the past only, the end point lies in this set with probability at most its size divided by `|P| - 2L`. Take for this set all points that are not good and all points that are reached by old words of length at most `2L + 2` in `T` from points visited before. It has size `o(1)n' = o(1)N = o(1)|P|`, since `K`, `M`, `L` are fixed. There are at most `2L` crossings. So with probability `1 - o(1)` the point `x` is good and no new crossing ends in its excluded set. We show that then the path does not end at `x`.

Let `z_0 = x`, and let `z_1, z_2, ...` be the end points of the new crossings. By induction every visited point has the form `u(z_k)` with an old word `u` of length at most `L`: this is clear for old steps and for new crossings, and both ends of a crossing that is already revealed have been visited before. For different `k` the sets of all points of this form are disjoint, since `u(z_k) = u'(z_l)` with `l < k` would mean that `z_k` is reached from `z_l` by an old word of length at most `2L`. For one `k` the point `u(z_k)` determines the element `u ∈ G`, since `z_k` is good.

Give the starting point the label `1 ∈ G`, and let `λ_k` be the label with which the path arrives at `z_k`, where a letter `g` multiplies the label by `g` from the left and a crossing does not change it. Define the label of the point `u(z_k)` as `uλ_k`. This depends only on the point. By induction the label carried by the path is always the label of the point where it is: this is clear for old steps and new crossings; at a crossing that is already revealed the labels of the two ends were equal when it was used first, and labels of points do not change. At the end the path carries the label `w`. If it ends at `x`, then `w = 1` in `G`, a contradiction. ∎

**(e) No cut of middle size.** For `U ⊆ X` let `∂U` be the number of pairs `(x, s)`, `s ∈ S_A ∪ S_B`, for which exactly one of `x` and `s(x)` (new action) is in `U`.

*Claim.* For each `κ ∈ (0, 1/2)` there is `η > 0`, depending only on `κ`, `K`, `M`, such that with probability `1 - o(1)` every `U ⊆ X` with `κn' ≤ |U| ≤ (1 - κ)n'` has `∂U > ηn'`.

*Proof.* Let `U` be a set with these sizes and `∂U ≤ ηn'`, where `η ≤ κ/(8M²K)`. Blocks are now the A-blocks and the sets `σ(D)`. If a block is neither contained in `U` nor disjoint from `U`, then one of its arrows is counted in `∂U`. If a cluster contains no such block, then all its blocks are contained in `U` or all are disjoint from `U`, since neighbours in the tree have a point in common. Call a cluster *cut* if neither is the case. So at most `ηn'` clusters are cut.

Let `F` be the set of all clusters whose blocks are contained in `U`, and `f = |F|`. Each point of `U`, up to `o(1)n'` points in small components, lies in an A-block of a cluster in `F` or of a cut cluster. So `κn' ≤ 2M²K(f + ηn') + o(1)n'`, and `f ≥ κn'/(4M²K) ≥ κ'N` with `κ' = κ/(8M²)`. In the same way `N - f ≥ κ'N`.

For a set `F` of clusters let `P_F` be the set of all `x ∈ P` whose A-block belongs to a cluster in `F`, and `P'_F` the set of all `y ∈ P` whose old B-block belongs to a cluster in `F`. These sets do not depend on `σ`. The point `x ∈ P` joins its A-block to `σ(D)`, where `D` is the old B-block of `σ^{-1}(x)`. If neither of the two clusters is cut, then `x ∈ P_F` if and only if `σ^{-1}(x) ∈ P'_F`. So `σ(P'_F)` and `P_F` differ in at most `4M²K · ηn' ≤ δN` points, where `δ = 16M⁴K²η`.

*The probability for a fixed `F`.* Let `p = |P_F|` and `q = |P'_F|`. If `|p - q| > δN`, the event is impossible. Otherwise `σ(P'_F)` is a uniformly random subset of `P` with `q` elements, and for `δ ≤ 1/4` the probability is at most

    2^{4h(δ)N} / binom(|P|, q),

where `h` is the binary entropy (note that `N ≤ |P| ≤ 4N`). Let `N_A, N_B` be the numbers of clusters of type A and B, and `f_A, f_B` the numbers of those in `F`. All but `o(1)N` clusters have a type. By the choice of `P`,

    p ≥ 4f_A,   |P| - p ≥ 4(N_A - f_A),   q ≥ 4f_B,   |P| - q ≥ 4(N_B - f_B).

Since `|p - q| ≤ δN`, the number `q` is at least the mean of `4f_A - δN` and `4f_B`, and so `q ≥ 2f - 2δN`; in the same way `|P| - q ≥ 2(N - f) - 2δN`. The number `binom(a + b, a)` increases with `a` and with `b`, and it changes by the factor `a/(a + b)` if `a` is replaced by `a - 1`. For `2δ ≤ κ'` we go from `a = 2f`, `b = 2(N - f)` down in at most `4δN` steps, and all factors are at least `κ'/2`. So

    binom(|P|, q)  ≥  (κ'/2)^{4δN} binom(2N, 2f)  ≥  (κ'/2)^{4δN} binom(N, f)².

*The sum over all `F`.* There are `binom(N, f)` sets `F` with `f` elements, and `binom(N, f) ≥ 2^{h(κ')N}/(N + 1)` for `κ'N ≤ f ≤ (1 - κ')N`. So the probability that a set `U` as above exists is at most

    (N + 1)² 2^{cN}   with   c = 4h(δ) + 4δ log₂(2/κ') - h(κ').

If `η`, and with it `δ`, is small enough, then `c < 0`, and this tends to 0. ∎

**(f) Choice.** By (d) and (e), for each `i` the following has probability `1 - o(1)`: the first `i` non-trivial elements of `G` fix a proportion at most `1/i` in the new action, and (e) holds for `κ = 1/3, ..., 1/(i + 2)` with numbers `η(κ)` that do not depend on `n`. So we can choose `σ = σ_n` such that this holds for `i = i_n`, where `i_n -> ∞` along `ω`. These choices define `Θ'`, a sofic embedding of `G`.

**(g) `Θ'` is an extreme point.** Take a cut of `Θ'`, given by `Y_n ⊆ X_n × {1..r_n}`. Let `Y_n^j ⊆ X_n` be the part of `Y_n` in the copy with the number `j`. The sum over `j` of `∂Y_n^j` is `o(1) n' r_n`. So for each `κ = 1/i` all but `o(1)r_n` of the numbers `j` satisfy `∂Y_n^j ≤ η(κ)n'`, and by (e) the proportion of `Y_n^j` is less than `κ` or more than `1 - κ`. Let `J_n` be the set of all `j` for which it is more than `1/2`. Then `Y_n` and `X_n × J_n` differ in a proportion `o(1)` of `X_n × {1..r_n}`, and `|J_n|/r_n` does not tend to 0. So by (P2) the cut has the class of the amplification of `Θ'` by `|J_n|` copies, which is `[Θ']`. By (P1) `[Θ']` is an extreme point. ∎

**Remark: a shorter way if `A` is infinite** (found by the AI agent pal-scout, checked only by the author of this page, not needed above). Let `ε > 0`, let `P ⊆ X` be a random set of proportion `ε`, and let `σ` be a random permutation of `P`. Let `A` act as before and `b ∈ B` by `σbσ^{-1}`. Fix `κ` and a non-trivial `b ∈ B`. Let `U` be a fixed set whose proportion lies between `κ` and `1 - κ`. About `ε²n'/3` disjoint pairs `(x, bx)` lie in `P`. The probability that `σ^{-1}(U)` separates fewer than `ηn'` of them is at most `2^{-cn'}` for small `η`, where `c > 0` depends only on `ε` and `κ`. Now choose `K` with `2/K < c`, and a finite set `S_A ⊆ A` that generates a group with at least `K` elements. Most points lie in pieces with at least `K` points that are connected under `S_A`. Cut these into connected parts with at least `K` and boundedly many points. If `U` has at most `ηn'` boundary pairs under `S_A`, then it is a union of such parts, except for at most `ηn'` parts and `o(1)n'` points. For small `η` there are at most `2^{2n'/K + o(1)n'}` such sets. So with probability `1 - o(1)` no set of middle size has a small boundary under `S_A` and `b`. Parts (d), (f) and (g) are as before.

## 2. Proof of Theorem 2

Let `G` be an infinite sofic group with property (T), `S` a finite symmetric generating set. We use Section 0 (with `B = G`) and Section 6 of `sofic-group-without-extreme-sofic-embeddings-proof`: the *pieces* of a sofic embedding are its orbits, all expanders with one constant `h` that depends only on `G` and `S`. There is `ρ > 0`, depending only on `G` and `S`, such that the following holds. Call two pieces *close* if there is a partial bijection between them with all three defects at most `ρ`. After leaving out a proportion `o(1)` of the pieces, for almost all `n` closeness is an equivalence relation, and between close pieces there is a partial bijection with all three defects at most `ε_n`, where `ε_n -> 0`.

*Expanders are extreme points.* This is Proposition 5.13 of arXiv:2107.01236. It also follows as in (g), since a transitive expander has no cut of middle size.

*Extreme points are expanders.* Let `[Ψ]` be an extreme point. By Section 6(b) there, one class of close pieces contains most points. Let `Z_n` be a piece of this class. The partial bijections with defects at most `ε_n` from `Z_n` to the other pieces of the class together show that `Ψ` has the class of the amplification of the sequence `(Z_n)`, by (P2). So `[Ψ]` is the class of the sofic embedding given by `(Z_n)`, which is an expander.

*The set is closed.* The pieces of `Θ` are fixed once; for each `j` below a further proportion `o(1)` of them is left out, which does not change the argument. Let `[Ψ_1], [Ψ_2], ...` be extreme points that converge to `[Θ]`, and let `δ > 0`. Choose `j` such that the distance from `[Ψ_j]` to `[Θ]` is small enough. As in Section 6(d) there, amplifications of `Θ` and of `Ψ_j` on sets of the same size are related by bijections `v_n` that commute with all `s ∈ S` outside a small proportion `ε`, and the pieces of both are taken together. By expansion, for all but a proportion `C'ε + o(1)` of the points `y` the piece of `y` is close to the piece of `v_n(y)`, where `C'` depends only on `h`, `ρ`, `S`. Most points `v_n(y)` lie in one class of close pieces of `Ψ_j`. So if `ε` was small enough, one class of close pieces of `Θ` has proportion at least `1 - δ` for almost all `n`. Closeness does not depend on `j` or on `δ`. So for each `n` take the largest class of close pieces of `Θ`; its proportion is at least `1 - δ` for almost all `n`, for every `δ > 0`, so it tends to 1. As in the last paragraph `[Θ]` is the class of an expander, so it is an extreme point. ∎

## 3. Proof of Theorem 3

*At most countably many extreme cuts.* Let `[Θ_p]` and `[Θ_q]` be cuts of `Θ` that are extreme points. After a further amplification, which changes neither the classes nor the proportions, `p` and `q` are given by subsets of the same sets `X_n × {1..r_n}`. If the intersection of these subsets has a proportion that does not tend to 0, then it gives a cut `Θ_{pq}` of `Θ_p` and of `Θ_q`, and (P1) gives `[Θ_p] = [Θ_{pq}] = [Θ_q]`. So for different classes the intersection has proportion `o(1)`. For an extreme cut `e` of `Θ` choose a projection `p_e` with `[Θ_{p_e}] = e`, and let `m(e) > 0` be its trace. For finitely many different extreme cuts `e_1, ..., e_k` there is a common amplification, in which the projections are disjoint, so `m(e_1) + ... + m(e_k) ≤ 1`. So for each `l` at most `l` extreme cuts `e` have `m(e) ≥ 1/l`, and there are at most countably many.

*Uncountably many cuts of a mixture.* Let `[Ψ_1] ≠ [Ψ_2]` be extreme points. Let `Θ` consist of `k_n` copies of `Ψ_1` and `l_n` copies of `Ψ_2` side by side, where `k_n, l_n -> ∞` and both parts have proportion `1/2 + o(1)`. It is the mixture of the two with weights `1/2`. For `λ ∈ (0, 1)` take only a part of the copies, such that the two kinds have the proportions `λ` and `1 - λ` in what is taken. This is a cut of `Θ` with the class `λ[Ψ_1] + (1 - λ)[Ψ_2]`. In a Banach space these points are different for different `λ`. For `F_2` there are two different extreme points by Theorems 5.12 and 6.8 and Proposition 5.13 of arXiv:2107.01236. This also follows from Theorem 1, since `Sof(F_2, P^ω)` is not a single point (arXiv:1112.2195, Observation 1.9). ∎

## 4. Proof of Theorem 4

A *face* of `C` is a non-empty convex subset `F` such that `x, y ∈ C`, `0 < λ < 1` and `λx + (1 - λ)y ∈ F` imply `x, y ∈ F`.

*Minimal among all faces.* Let `F` be a minimal face with two different points `x, y`. Since `C` is closed and bounded, there is a largest number `s ≥ 1` with `e = x + s(y - x) ∈ C`. If `s > 1`, then `y` lies between `x` and `e`, so `e ∈ F`; if `s = 1`, then `e = y ∈ F`. The set of all `z ∈ C` for which there are `z' ∈ C` and `0 < λ ≤ 1` with `e = λz + (1 - λ)z'` is the smallest face that contains `e`. It is contained in `F`, so it is `F`, and it contains `x`. So `e = λx + (1 - λ)z'` with `z' ∈ C`, and `λ < 1` since `e ≠ x`. Then `z' = e + (λ/(1 - λ))(e - x)` lies in `C` beyond `e`, against the choice of `s`.

*Minimal among the closed faces.* Let `F` be a minimal closed face with two different points `x, y`. Take a continuous linear functional `φ` with `φ(x) ≠ φ(y)`. By the theorem of Bishop and Phelps the functionals that attain their maximum on the closed bounded convex set `F` are dense in the dual space. So we may assume that `φ` attains its maximum on `F`. The points of `F` where it does form a closed face of `F`, hence of `C`, and it is smaller than `F`, since `φ` is not constant on `F`. This is a contradiction. ∎

## 5. Proof of Theorem 5

If `G` is finite, every sofic embedding is given by free actions, up to a proportion `o(1)`, and two of them on sets of the same size are conjugate. Let `G` be infinite with property (T), and let `Θ_1, Θ_2` be sofic embeddings on sets `X_n, X'_n` of the same size whose amplifications by `r_n` copies are conjugate. Take the pieces of both together, as in Section 2. The conjugacy gives bijections `v_n: X_n × {1..r_n} -> X'_n × {1..r_n}` that commute with all `s ∈ S` outside a proportion `o(1)`. As in the lemma in Section 1 of `sofic-group-without-extreme-sofic-embeddings-proof`, for most points `y` the piece of `y` is close to the piece of `v_n(y)`. For a class `c` of close pieces let `α(c)` and `β(c)` be the numbers of points of `X_n` and of `X'_n` in pieces of this class. Then the sum of `|α(c) - β(c)|` over all classes is `o(1)|X_n|`. The sizes of two pieces of one class differ by a factor `1 + o(1)`, uniformly. So in each class one can match pieces of `X_n` with pieces of `X'_n` one to one, such that the pieces that are left over contain together `o(1)|X_n|` points. Matched pieces are related by partial bijections with all three defects at most `ε_n`. All these partial bijections together give a partial bijection from `X_n` to `X'_n` that is defined at most points and commutes with all `s ∈ S` at most points. Since the two sets have the same size, it extends to a bijection, which conjugates `Θ_1` to `Θ_2`. ∎
