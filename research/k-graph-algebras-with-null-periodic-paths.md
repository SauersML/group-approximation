---
rg: 2
id: k-graph-algebras-with-null-periodic-paths
kind: claim
title: "Simple k-graph algebras whose periodic paths are a null set for every graph trace have nuclear dimension at most 1, given two preprints of 2026"
distinct_from:
  evans-sims-2-graph-algebra-is-af: "that is one skeleton, without the preprints; this is the general statement, with a test on the skeleton."
  nuclear-dimension-of-simple-k-graph-algebras: "that allows periodic paths of positive measure and has another condition; here the number of graph traces and the skeleton are free."
---
**Status.** Written by hand on 2026-12-16. One AI referee read it, also after the last changes, and found no error in the arguments, on condition that the preprints below are right. No human has reviewed it, and there is no Lean proof.

**What rests on preprints.** Theorems 1, 2 and 4 use two preprints of October 2026 that are not refereed as far as we know: G. Elek and Á. Timár ([arXiv:2610.06713](https://arxiv.org/abs/2610.06713)) for towers, and C. Liu, X. Ma and J. Wu ([arXiv:2610.08511](https://arxiv.org/abs/2610.08511)) for comparison. Both build on E. Glasner and C. Liu ([arXiv:2609.23702](https://arxiv.org/abs/2609.23702)), so they are not independent of each other. The principal extension (Step 1), Proposition 3 and Example 5 do not use them.

## Question

A. an Huef and D. P. Williams ([arXiv:2412.10241](https://arxiv.org/abs/2412.10241), version 4, January 2026, page 2): "it is currently not known if simple C\*-algebras of 2-graphs, generally viewed as a tractable class, have finite nuclear dimension." This page answers it when the periodic paths have measure 0, and gives an example without cycles in which they do not have measure 0. Such behaviour was known before, see "What was known".

## Statements

All groupoids are Hausdorff, ample and second countable. `M(G)` is the set of invariant probability measures on the unit space. We call `G` *essentially free* if for every `μ ∈ M(G)` almost every point has trivial isotropy.

**Theorem 1** (given the preprints of Elek and Timár and of Liu, Ma and Wu)**.** Let `G` be minimal and topologically amenable, with compact infinite unit space `X` and `M(G) ≠ ∅`. If `G` is essentially free, then `C*_r(G)` is simple and absorbs the Jiang-Su algebra `Z`. So its nuclear dimension is at most 1, and it is classified by its Elliott invariant.

For principal `G` this is due to Elek and Timár together with Ma and Wu.

Let `Λ` be a row-finite `k`-graph without sources, with countably many vertices. A *graph trace* is a function `g: Λ^0 -> [0,∞)`, not 0, with `g(v) = sum of g(s(λ)) over λ ∈ vΛ^n` for all `v` and `n`. It gives an invariant measure `μ_g` on the infinite paths with `μ_g(Z(λ)) = g(s(λ))`. A path `x` is *periodic* if `σ^a x = σ^b x` for some `a ≠ b`.

**Theorem 2** (given the same preprints)**.** Let `C*(Λ)` be simple. If for every graph trace `g` the periodic paths are a null set for `μ_g`, then `C*(Λ)` has nuclear dimension at most 1. Its corners at the vertices are classified by their Elliott invariants, and so is `C*(Λ)` up to stable isomorphism.

This includes the case without a graph trace. There `C*(Λ)` is purely infinite.

**Proposition 3 (a test that sees only the skeleton).** For a graph trace `g`, a vertex `w` with `g(w) > 0` and `m ∈ N^k` let `π_m^w` be the probability measure on `Λ^0` with

    π_m^w(u) = |wΛ^m u| g(u) / g(w).

Suppose that for all `m ≠ n` with `m ∧ n = 0` there is a `c > 0` such that the total variation distance of `π_m^w` and `π_n^w` is at least `c` for every such `w`. Then the periodic paths are a null set for `μ_g`.

**Theorem 4 (the factorisation rules do not matter;** given the same preprints**).** Let `Λ` and `Λ'` be cofinal row-finite 2-graphs without sources that have the same skeleton, with vertex matrices `M_1, M_2`. Suppose that each graph trace satisfies the test of Proposition 3, that there is at least one graph trace, and that `1 - M_1^t` and `1 - M_2^t` have no common kernel in `ZΛ^0`. Then `C*(Λ)` and `C*(Λ')` are stably isomorphic.

The skeleton of the two 2-graphs of Evans and Sims satisfies all this. For `m = (d,0)` and `n = (0,d)` the two distributions have only the vertex `v(i,j+d)` in common, and their distance is `1 - 2^(-d)`. For the other degrees the rows are different. So Theorem 4 contains the main theorem of the page `evans-sims-2-graph-algebra-is-af`, which has a proof without the recent preprints.

**Example 5 (the rules can matter).** There is one skeleton, with one vertex in each row, and three choices of rules, such that `C*(Λ)` is
1. not simple;
2. simple, with exactly one trace up to scaling;
3. simple, and the traces, normalized at a vertex, form the simplex of all probability measures on the circle.

In case 3 almost every path is periodic, although `C*(Λ)` is simple. Theorem 2 says nothing about it.

## Proof of Theorem 1

`M(G) ≠ ∅` and minimality give full support for each `μ ∈ M(G)`. So the set `X_0` of the points with trivial isotropy is dense, and `C*_r(G)` is simple. No point of `X` is isolated.

**Step 1. A principal extension.** *There are a compact metrizable zero-dimensional space `Y` with an action of `G` and an equivariant continuous surjection `π: Y -> X`, such that `Y ⋊ G` is minimal and principal and `π` is one-to-one over `X_0`.*

Let `𝒮` be a countable set of compact open bisections that is a base of the topology of `G`, contains `X`, and is closed under products and inverses. For `S ∈ 𝒮` and `x ∈ s(S)` we write `S(x) = r(Sx)`. For `B ∈ 𝒮` let `U_B` be the set of all `x ∈ s(B)` with `B(x) ≠ x`. It is open. There is a continuous `c_B: U_B -> {0,1,2}` with `c_B(x) ≠ c_B(B(x))` if `x` and `B(x)` are in `U_B`: write `U_B` as a disjoint union of compact open sets `W_1, W_2, ...` with `B(W_i) ∩ W_i = ∅`, and on `W_i` take the first colour that is not used by the at most two neighbours in `W_1, ..., W_(i-1)`. Put `c_B = *` outside `U_B`.

Each `c_B` is continuous at each `x ∈ X_0`. If `x ∈ U_B` or `x ∉ s(B)` this is clear. Otherwise `B(x) = x`, so the arrow of `B` at `x` is a unit, and near `x` the bisection `B` consists of units, where `c_B = *`.

For `x ∈ X_0` let `f(x)` be the family of all `c_B(S(x))`, `B, S ∈ 𝒮`, with one more value for `x ∉ s(S)`. Let `Y` be the closure of the graph of `f` in the product of `X` and a countable power of a five-point set, and let `π` be the projection to `X`. `X_0` is invariant, so `f` is continuous at each point of `X_0`, and the fibre over such a point has one element. An arrow `g ∈ T ∈ 𝒮` with source `π(y)` acts by `(g y)_(B,S) = y_(B,ST)` on the second coordinate. On the graph of `f` this is `c_B(S(T(x)))`. It does not depend on `T`, because two bisections in `𝒮` that contain `g` agree near `π(y)`. So `G` acts continuously on `Y`.

*`Y ⋊ G` is principal.* Let `g y = y` for an arrow `g` that is not a unit, and `x = π(y)`. Choose `B ∈ 𝒮` with `g ∈ B` and without units. `y` is a limit of points of the graph over `x_n ∈ X_0`, with `x_n -> x`. For large `n` the points `x_n` and `B(x_n)` are in `s(B)`, since `B(x) = x`. They are in `X_0`, and `B` has no units, so they are in `U_B`. So `c_B(x_n) ≠ c_B(B(x_n))`. In the limit `y_(B,X) ≠ y_(B,B)`. But `y_(B,B) = (g y)_(B,X) = y_(B,X)`, a contradiction.

*`Y ⋊ G` is minimal.* A nonempty closed invariant set in `Y` is mapped onto `X`. So it contains the whole graph of `f`, and this is dense. ∎

`Y ⋊ G` is again ample, Hausdorff, second countable and topologically amenable. `Y` is a Cantor set. Every `μ ∈ M(G)` gives measure 1 to `X_0`, so it has exactly one lift to `Y`. So `ν -> π_*ν` is a homeomorphism from `M(Y ⋊ G)` to `M(G)`. By G. Elek and Á. Timár ([arXiv:2610.06713](https://arxiv.org/abs/2610.06713), Theorem 1), `Y ⋊ G` is almost finite in the sense of Matui.

**Step 2. Towers in X.** *Let `𝔅` be a finite set of compact open bisections of `G`, closed under inverses, let `m ∈ N` and `δ > 0`. There are finitely many clopen sets `V_a ⊂ X`, compact open bisections `B_(a,1), ..., B_(a,l_a)` with source `V_a`, and numbers `h(a,i) ∈ {0, 1/m, ..., 1}` such that*
- *the sets `r(B_(a,i))` are pairwise disjoint;*
- *if `h(a,i) > 0` and `B ∈ 𝔅`, then `r(B_(a,i)) ∩ s(B) = ∅` or `B B_(a,i) = B_(a,i')` for some `i'`, and then `|h(a,i) - h(a,i')| <= 1/m`;*
- *for every `μ ∈ M(G)` the union of the `r(B_(a,i))` with `h(a,i) = 1` has measure more than `1 - δ`.*

First in `Y`. Almost finiteness gives a compact open principal subgroupoid `K` with unit space `Y` such that in each class of `K` the points with a `𝔅`-neighbour outside the class are at most the part `η` of the class. Let `D` be the clopen set of these points. Then `ν(D) <= η` for every invariant `ν`. Let `h(y)` be the minimum of 1 and `1/m` times the distance from `y` to `D` in the graph of the `𝔅`-neighbours. Then `ν{h < 1} <= (1 + |𝔅|)^m η`, which is less than `δ/2` for small `η`. `K` is a finite union of towers. We cut their bases until each level is given by one bisection from `𝒮`, until `h` is constant on each level, and until for each `B ∈ 𝔅` the arrows of `B` behave in the same way on the whole level. This gives the statement for `Y`, with clopen bases `V'_a ⊂ Y`.

Now go down. For a clopen `V ⊂ Y` let `V°` be the set of all `x ∈ X` with `π^(-1)(x) ⊂ V`. It is open. If `ν` is invariant and `μ = π_*ν`, then `μ(V°) = ν(V)`, since the fibres over `X_0` have one point. Write `V°` as an increasing union of clopen sets `V^n`. The functions `μ -> μ(V^n)` are continuous on the compact space `M(G)` and increase to the continuous function `ν(V)`. By Dini's theorem the convergence is uniform. So we can choose clopen `V_a ⊂ (V'_a)°` such that the total loss, summed over all levels, is less than `δ/2` for all `μ` at the same time.

The first two properties stay true. Let `r(B_(a,i) x) = r(B_(b,j) x')` with `x ∈ V_a`, `x' ∈ V_b`. Take `y` over `x`. The arrow from `x` to `x'` moves `y` to a point `y'` over `x'`. All points over `x` are in `V'_a`, and all points over `x'` are in `V'_b`. So the levels `(a,i)` and `(b,j)` in `Y` meet, and are equal. And if `B B_(a,i) = B_(a,i')` holds as an equality of arrows over all `y ∈ V'_a`, it holds over all `x ∈ V_a`. ∎

**Step 3. Division.** *Let `V_1, ..., V_q ⊂ X` be clopen, `n ∈ N` and `ε > 0`. Each `V_a` contains `n` disjoint clopen sets that are equivalent by compact open bisections, such that the rest of `V_a` has measure less than `ε` for all `μ ∈ M(G)`.* Apply Step 2 again, with a set `𝔅` such that each point has at least `H` neighbours. This is possible, since all orbits are infinite and `X` is compact. Leave out the towers without a level with `h = 1`. The others have at least `H` levels. Cut the bases such that each level is in `V_a` or disjoint from it, for each `a`. In each tower distribute the levels in `V_a` over `n` groups of equal size. Fewer than `n` levels are left. The rest has measure at most `n/H + δ`. ∎

**Step 4. Conclusion.** Let `n`, a finite set `F = {1_B : B ∈ 𝔅}`, `ε > 0` and a nonzero positive `a_0 ∈ C*_r(G)` be given. There is a nonempty clopen `V` with `1_V ≾ a_0` (Brown, Clark and Sierakowski, [arXiv:1403.4959](https://arxiv.org/abs/1403.4959), Lemma 3.2). By compactness of `M(G)` the number `min μ(V)` is positive. Take the towers of Step 2 for `m > n^2/ε` and `2δ < min μ(V)`, and then divide the bases `V_a` by Step 3 with a rest so small that all rests in all levels together have measure less than `δ`. The formula

    φ(e_jk) = sum over a and i of  h(a,i) 1_[B_(a,i) S_(a,j) S_(a,k)^(-1) B_(a,i)^(-1)]

defines a completely positive contractive order zero map `M_n -> C*_r(G)`. As on the page `evans-sims-2-graph-algebra-is-af`, Steps 3 and 4 of the proof of Theorem 2, it commutes with `F` up to `ε`, and `1 - φ(1) <= 1_W` for a clopen `W` with `μ(W) < 2δ < μ(V)` for all `μ`. By C. Liu, X. Ma and J. Wu ([arXiv:2610.08511](https://arxiv.org/abs/2610.08511), Theorem B), `G` has comparison, so `1_W ≾ 1_V ≾ a_0`. So `C*_r(G)` is tracially `Z`-absorbing. By Hirshberg and Orovitz ([arXiv:1208.2444](https://arxiv.org/abs/1208.2444)) it absorbs `Z`. The bound for the nuclear dimension is due to Castillejos, Evington, Tikuisis, White and Winter (Invent. Math. 224, 2021). The UCT holds for amenable groupoids (Tu). Unital simple separable nuclear `Z`-absorbing algebras with the UCT are classified by the Elliott invariant; for a proof and the history see J. Carrión, J. Gabe, C. Schafhauser, A. Tikuisis and S. White ([arXiv:2307.06480](https://arxiv.org/abs/2307.06480)). ∎

## Proof of Theorem 2

Let `v` be a vertex, `X = Z(v)`, and let `G` be the path groupoid restricted to `X`. `C*(G)` is a full corner of `C*(Λ)`. If `X` is finite, the corner is a matrix algebra, because simplicity excludes isotropy there. Let `X` be infinite. `G` is minimal, amenable, and has a dense set of points with trivial isotropy, because `C*(Λ)` is simple.

*No invariant probability measure.* Then `C*(G)` is a Kirchberg algebra with the UCT (Liu, Ma and Wu, Theorem 6.3). It has nuclear dimension 1 (E. Ruiz, A. Sims and A. Sørensen, [arXiv:1406.2045](https://arxiv.org/abs/1406.2045)) and is classified by its K-theory and the class of the unit (Kirchberg and Phillips).

*Otherwise* let `μ ∈ M(G)`. Then `g(w) = μ(Z(λ))`, for a path `λ` from `w` to `v`, does not depend on `λ`. `g` extends to a graph trace on all of `Λ`: for each vertex `w` cofinality and compactness of `Z(w)` give an `n` such that all sources of paths in `wΛ^n` are sources of paths with range `v`. So `μ` is the restriction of some `μ_g`. Isotropy at a path means that it is periodic. So `G` is essentially free, and Theorem 1 applies. `C*(Λ)` is stably isomorphic to the corner. So its nuclear dimension is at most 1 too, and it is classified up to stable isomorphism. ∎

## Proof of Proposition 3

Let the periodic paths have positive measure. If `σ^a x = σ^b x` with `a ≠ b`, put `m = a - (a ∧ b)`, `n = b - (a ∧ b)` and `z = σ^(a∧b) x`. Then `σ^m z = σ^n z`. So for some `m ≠ n` with `m ∧ n = 0` the closed set `K = {z : σ^m z = σ^n z}` has positive measure. By Lévy's zero-one law, for almost every `z ∈ K` the part of `K` in `Z(z(0,N))`, `N = (j, ..., j)`, tends to 1 for `j -> ∞`. The shift `σ^N` maps `K ∩ Z(z(0,N))` into `K ∩ Z(w)` with `w = z(N)`, and it maps `Z(z(0,N))` onto `Z(w)` and preserves `μ_g`. So the part of `K` in `Z(w)` tends to 1. For a random path `y` in `Z(w)` the vertex `y(m)` has the distribution `π_m^w`, and `y(n)` has the distribution `π_n^w`. On `K` they are equal. So the distance of `π_m^w` and `π_n^w` tends to 0, against the assumption. ∎

## Proof of Theorem 4

By Proposition 3 almost all paths are not periodic, for each graph trace. Each graph trace of a cofinal graph is positive at each vertex. So the paths that are not periodic are dense, and both algebras are simple. The groups `K_0` and `K_1` are the cokernel of `(1 - M_1^t, 1 - M_2^t)` and the middle homology of the complex given by the two matrices (D. G. Evans, [arXiv:math/0406458](https://arxiv.org/abs/math/0406458), Proposition 3.16; the second summand of `K_0` is the common kernel, and it is 0). They depend only on the skeleton, and so do the classes of the vertices. By essential freeness each trace on a corner comes from an invariant measure, so from a graph trace (the argument is on the page `evans-sims-2-graph-algebra-is-af`). A trace is determined on `K_0` by its values on the vertices. So the groups, the traces and the pairing are the same. The order of `K_0` is determined by the traces, since the algebras absorb `Z` (Gong, Jiang and Su). By Theorem 2 the corners at the same vertex are isomorphic. ∎

## Example 5

There is one vertex `v_j` for each `j >= 0`. Put `n_j = 2^(j+1)`. From `v_(j+1)` to `v_j` there are `n_j` edges `e_a` of degree (1,0) and `n_j` edges `f_a` of degree (0,1), with labels `a ∈ Z/n_j`. The rule for `v_j` is a bijection `(a,b) -> (c,d)` of `Z/n_j × Z/n_(j+1)`, which means `e_a f_b = f_c e_d`. Any choice of bijections gives a 2-graph. There is exactly one graph trace with value 1 at `v_0`, `g(v_j) = 1/(n_0 ... n_(j-1))`. Each 2-graph of this kind is cofinal. For an infinite path `z` let `e(i,l)` and `f(i,l)` be the labels of its edges of degree (1,0) and (0,1) that start at the place `(i,l)` of the grid. If the range of `z` is `v_j`, these edges are in row `j+i+l`. In a random path the labels along a monotone way through the grid are independent and uniform.

A degree that is not of the form `(d,-d)` changes the row. So we only have to look at the sets `K_d = {z : σ^(d,0) z = σ^(0,d) z}` for `d >= 1`. For degrees with a common part, `m = p + (d,0)` and `n = p + (0,d)`, a path `z` that is not in `K_d` gives one with `σ^m ≠ σ^n`: put a path of degree `p` in front of `z`.

**Case 1.** The rule is `(c,d) = (a,b)`. Then `σ^(1,0) z = σ^(0,1) z` for every path. So `C*(Λ)` is not simple.

**Case 2.** Write `b = b_0 + n_j b_1` with `0 <= b_0 < n_j` and `b_1 ∈ {0,1}`. The rule is `(c,d) = (b_0, a + n_j b_1)`, with `0 <= a < n_j`. So `e(i,l+1)` is congruent to `e(i,l)` modulo the smaller of the two numbers `n`. For `z ∈ K_d` with range `v_j` we have `e(d,0) = e(0,d)`, and this is congruent to `e(0,0)` modulo `n_j`. But `e(0,0)` and `e(d,0)` are independent. So `K_d` has at most the part `1/n_j <= 1/2` of each `Z(v_j)`. By the density argument in the proof of Proposition 3, `K_d` is a null set. So the algebra is simple. All `Z(λ)` with source `v_J` are equivalent by compact open bisections, so clopen sets can be compared by their measure, as for the skeleton of Evans and Sims. So Theorem 2 of the page `evans-sims-2-graph-algebra-is-af` applies, without the preprints: the corners absorb `Z`. By the argument there they have one trace.

**Case 3.** The rule is `(c,d) = (a,b)` for `b ≠ 1` and `(c,d) = (a+1, 1)` for `b = 1`. In terms of the labels,

    e(i,l+1) = f(i+1,l),    f(i,l) = e(i,l) + [f(i+1,l) = 1].      (*)

*Almost every path is periodic.* A square in row `r` is exceptional (`b = 1`) with probability `1/n_(r+1)`. A path with range `v_0` has `r+1` squares in row `r`, and the sum of `(r+1)/n_(r+1)` is finite. By Borel and Cantelli almost every path `x` has only finitely many exceptional squares. So `z = σ^(c,c) x` has none for large `c`, and as in case 1 `σ^(1,0) z = σ^(0,1) z`. The isotropy group of `x` is `{(d,-d) : d ∈ Z}`.

*The algebra is simple.* `Λ` is cofinal. So we have to find, for all `j` and `d >= 1`, a path `z` with range `v_j` that is not in `K_d` (D. Robertson and A. Sims, *Simplicity of C\*-algebras associated to higher-rank graphs*, 2007). Let `z'` be the path with range `v_(j+d+2)` in which all labels are 2. It has no exceptional squares, so it exists. Let `z = λ z'`, where `λ` consists of `d+2` edges `e`, the last one with label 1, and the others arbitrary. We use (*).
- *All labels `f` in the rows `>= j+d+2` are 2.* For `i >= d+2` this is the choice of `z'`. For smaller `i` we go down in `i`: here `l >= 1`, and `f(i,l) = f(i+1,l-1) + [f(i+1,l) = 1] = 2`.
- *All labels `f` in row `j+d+1` with `i <= d+1` are 1.* First `f(d+1,0) = e(d+1,0) + 0 = 1`. Then `f(i,d+1-i) = f(i+1,d-i) + 0 = 1`.
- *Row `j+d`.* For `1 <= i <= d` we have `e(i-1,d-i+1) = f(i,d-i) = e(i,d-i) + 1`. So `e(0,d) = e(d,0) + d`.

Since `0 < d < n_(j+d)`, the first edges of `σ^(0,d) z` and `σ^(d,0) z` are different. So `z` is not in `K_d`.

*The traces.* `μ` is the only invariant probability measure on `Z(v_0)`. By S. Neshveyev (*KMS states on the C\*-algebras of non-principal groupoids*, J. Operator Theory 70, 2013) the traces on the corner at `v_0` correspond to the invariant measurable families of traces on the algebras of the isotropy groups. Here these are probability measures on the circle, one for almost every `x`. Arrows do not change the degree of an isotropy element. So the family is constant on orbits, and by ergodicity it is constant. So the traces are the probability measures on the circle.

In all three cases `K_0` and `K_1` are isomorphic to `Z[1/2]`, with the same classes of the vertices. So the simple algebras of the cases 2 and 3 have the same K-theory and differ in their traces. The test of Proposition 3 fails for this skeleton, since `π_m^w = π_n^w` for `m = (d,0)`, `n = (0,d)`.

## What was known

- H. Matui, D. Kerr, X. Ma and J. Wu: almost finite minimal groupoids have tracially `Z`-stable algebras, also if they are not principal.
- Elek and Timár (October 2026): minimal, principal, amenable ample groupoids with an invariant measure are almost finite. Liu, Ma and Wu (October 2026): comparison for all minimal amenable ample groupoids. The paper of Elek and Timár is for principal groupoids only. The paper of Liu, Ma and Wu gives no towers. Theorem 1 follows from the two by the extension in Step 1.
- On 2026-12-16 we made ten web searches on this and looked at the papers named here. We found neither Theorem 1 nor Theorem 2. MathSciNet and zbMATH were not searched.
- For group actions that are essentially free: E. Gardella, S. Geffen, R. Gesing, G. Kopsacheilis and P. Naryshkin, *Essential freeness, allostery and Z-stability of crossed products* ([arXiv:2405.04343](https://arxiv.org/abs/2405.04343)). Their Theorem A gives towers up to small measure for essentially free actions of amenable groups on zero-dimensional spaces. They note that this fails without essential freeness.
- X. Wu, M. Zhao and X. Ma ([arXiv:2512.01325](https://arxiv.org/abs/2512.01325)) call essentially free groupoids essentially principal. They note that there are minimal, amenable, topologically free groupoids that are neither almost finite nor purely infinite, because they are not essentially free. Case 3 of Example 5 is of this kind: in an almost finite groupoid a compact open bisection without units fixes only a null set of points, since a principal subgroupoid moves such points out of its classes; and the invariant measure excludes pure infiniteness.
- D. Pask, I. Raeburn, M. Rørdam and A. Sims ([arXiv:math/0512254](https://arxiv.org/abs/math/0512254), 2005, Theorem 7.2) already have simple 2-graph algebras for which the traces are all probability measures on the circle, as in case 3 of Example 5. Their 2-graphs, rank-2 Bratteli diagrams, contain cycles. Their algebras are limits of circle algebras. Example 5 has no cycles, and it compares three choices of rules on one skeleton.
- D. Pask, A. Sierakowski and A. Sims: simple `k`-graph algebras are stably finite or purely infinite if a semigroup of the graph is almost unperforated.

## Where it stops

Simple 2-graph algebras for which periodic paths have positive measure, as in case 3. The page `nuclear-dimension-of-simple-k-graph-algebras` treats most of them, and case 3 too, by another method. There the traces are not determined by the graph traces, and towers of a principal subgroupoid cannot be almost invariant. In the examples of Pask, Raeburn, Rørdam and Sims the algebras are limits of circle algebras. So they have nuclear dimension at most 1, by the permanence properties of W. Winter and J. Zacharias (*The nuclear dimension of C\*-algebras*, 2010). By S. Evington and others ([arXiv:2610.09390](https://arxiv.org/abs/2610.09390), Theorem A) it would be enough to show that the Cuntz semigroup is almost unperforated.
