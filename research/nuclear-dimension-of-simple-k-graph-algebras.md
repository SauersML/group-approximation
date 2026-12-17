---
rg: 2
id: nuclear-dimension-of-simple-k-graph-algebras
kind: claim
title: "A simple k-graph algebra has nuclear dimension at most 1 if it has finitely many extreme graph traces, or if almost every path is equivalent to infinitely many others in degree 0, with no condition on periodic paths, given a preprint of 2026"
distinct_from:
  k-graph-algebras-with-null-periodic-paths: "that needs the periodic paths to be a null set and uses towers; this allows periods of positive measure and uses matrix units without towers."
---
**Status.** Written by hand on 2026-12-16. An AI referee read every proof line by line and found it correct, given the preprint below. The text changes that this referee asked for were made afterwards. No human has reviewed the page, and there is no Lean proof.

**What rests on a preprint.** Theorems 1 and 2 use one preprint of October 2026: C. Liu, X. Ma and J. Wu ([arXiv:2610.08511](https://arxiv.org/abs/2610.08511), Theorem B), for comparison. It builds on E. Glasner and C. Liu ([arXiv:2609.23702](https://arxiv.org/abs/2609.23702)). Theorem 3 and the lemmas do not use them. The sentence after Theorem 3 also uses the page `k-graph-algebras-with-null-periodic-paths`, and with it G. Elek and Á. Timár ([arXiv:2610.06713](https://arxiv.org/abs/2610.06713)).

## Question

A. an Huef and D. P. Williams ([arXiv:2412.10241](https://arxiv.org/abs/2412.10241), version 4, January 2026, page 2): "it is currently not known if simple C\*-algebras of 2-graphs, generally viewed as a tractable class, have finite nuclear dimension." The page `k-graph-algebras-with-null-periodic-paths` answers this when the periodic paths have measure 0. Here nothing is assumed about periodic paths. There is a condition on the skeleton instead, which holds for the 2-graphs of D. G. Evans and A. Sims ([arXiv:1112.4549](https://arxiv.org/abs/1112.4549)) in Example 6.1, for `Λ_I` and `Λ_II`, and for the 2-graph `𝒳` of Figure 3.

## Statements

Groupoids are Hausdorff, ample and second countable. `M(G)` is the set of invariant probability measures on the unit space. For a bisection `B` and `x ∈ s(B)` let `Bx` be the arrow in `B` with source `x`, and `B(x)` its range. `|I|` is the length of an interval `I` in the circle `R/Z`, and `‖t‖` the distance of `t ∈ R/Z` from 0.

**Property (U).** For each finite set `𝔅` of compact open bisections, each partition `𝒞` of the unit space `X` into finitely many clopen sets, and each `ε > 0` there is a locally constant function `U: X -> R/Z` such that for all `μ ∈ M(G)`:
- the sum over `C ∈ 𝒞` of `sup_I |μ(C ∩ U^(-1)(I)) - |I| μ(C)|` is less than `ε`;
- `μ{x ∈ s(B) : ‖U(B(x)) - U(x)‖ > ε} < ε` for `B ∈ 𝔅`.

So `U` is almost invariant, uniformly distributed, and independent of any given finite set of data, for all invariant measures at the same time.

**Theorem 1** (given the preprint)**.** Let `G` be minimal, effective and topologically amenable, with compact infinite unit space `X` and `M(G) ≠ ∅`. Suppose that there is a continuous homomorphism `c: G -> Γ` to a countable discrete abelian group whose kernel is principal. If (U) holds, or if `M(G)` has only finitely many extreme points, then `C*_r(G)` is simple and absorbs the Jiang-Su algebra `Z`. So its nuclear dimension is at most 1.

The isotropy may have positive measure.

Now let `Λ` be a row-finite `k`-graph without sources, with countably many vertices. Graph traces `g` and their measures `μ_g` are as on the page above. We write `1` for the degree `(1, ..., 1)` when it is multiplied by a number.

**Theorem 2** (given the preprint)**.** Let `C*(Λ)` be simple. Suppose that one of the following holds for some vertex `v`.
- (a) There are only finitely many extreme graph traces, up to scaling (or none).
- (b) For each graph trace `g` and each `R` the sum of `|vΛ^(t1) w| g(w)` over all vertices `w` with `|vΛ^(t1) w| <= R` tends to 0 for `t -> ∞`.

Then `C*(Λ)` has nuclear dimension at most 1. Its corners at the vertices are classified by their Elliott invariants, and so is `C*(Λ)` up to stable isomorphism.

Condition (b) says: for almost every path `x` with range `v` the number of paths of degree `t1` from `x(t1)` to `v` tends to infinity. It can be read off the skeleton. It means that almost every path is equivalent to infinitely many others by arrows of degree 0.

**Theorem 3.** Let `Λ` be a 2-graph such that `C*(Λ)` is simple, with a graph trace.
1. If `Λ` has a cycle, that is, a path of degree not 0 with the same range and source, then each corner of `C*(Λ)` at a vertex is a limit of finite sums of matrix algebras over `C(T)`. So the nuclear dimension is at most 1.
2. If `Λ` has no cycle, then for each extreme graph trace `g` the periods of `μ_g`-almost every path form the group 0 or a group `Z(a,-b)` with `a, b > 0`.

Together with the page `k-graph-algebras-with-null-periodic-paths`, and given the preprints used there (Elek and Timár; Liu, Ma and Wu), this leaves the question of an Huef and Williams open only for 2-graphs with all of these properties: no cycles; infinitely many extreme graph traces; for some graph trace periods `(a,-b)` on a set of positive measure; for some graph trace condition (b) fails.

## Almost central matrix units in measure

Let `G` be as in Theorem 1, and `μ ∈ M(G)` extreme, so ergodic. A *system of matrix units* is a family of Borel bisections `E_ab`, `1 <= a, b <= n`, with `E_ab E_bc = E_ac`, `E_ab^(-1) = E_ba`, where `E_aa = V_a` are disjoint sets in `X`. For a bisection `B` the *bad set* of the system is the set of all `x` such that `(B E_ab) x ≠ (E_ab B) x` for some `a, b`. Here both sides are sets with at most one arrow, and one of them can be empty. For a finite set `𝔅` of bisections the *defect* `D` of the system is the union of the bad sets for all `B ∈ 𝔅` and the complement of `V_1 ∪ ... ∪ V_n`. If all bisections are compact and open, `D` is clopen.

**Lemma 1.** *For all `n`, `δ > 0` and each finite set `𝔅` of compact open bisections there is a system of Borel matrix units with `μ(V_1 ∪ ... ∪ V_n) = 1` whose bad sets for all `B ∈ 𝔅` have measure less than `δ`.*

*Proof.* Isotropy. The set `c(G_x^x)` is constant on orbits, since `c(g h g^(-1)) = c(h)`. As `μ` is ergodic, it is almost everywhere one subgroup `H` of `Γ`. And `c` is injective on `G_x^x`, since its kernel is principal.

The orbit relation. Let `R` be the equivalence relation of `G` on `X`. The invariant means of the amenable groupoid `G` can be pushed from `G^x` to the orbit of `x`. So `R` is amenable for `μ`. By A. Connes, J. Feldman and B. Weiss (*An amenable equivalence relation is generated by a single transformation*, 1981) `R` is generated, up to a null set, by one automorphism `T`. All orbits of `G` are dense, so infinite. So `μ` has no atoms, and `T` is aperiodic.

A section. Choose in a Borel way an arrow from `x` to `T(x)` for each `x`. The products of these arrows and their inverses give a Borel homomorphism `σ: R -> G`, where `σ(y,x)` is an arrow from `x` to `y`. For `g ∈ G` with range `y` and source `x` put `θ(g) = c(g) - c(σ(y,x))`. This is a homomorphism with values in `H`. And `g` is determined by `(y,x)` and `θ(g)`. So up to a null set `G` is the product of `R` and the group `H`.

Matrix units. By Dye's theorem we can take for `(X,μ)` the space of the sequences `x = (x_1, x_2, ...)` in `{1, ..., n}` with the uniform product measure, and for `R` the equality of tails. Let `e^j_ab` be the map that is defined for `x_j = b` and changes `x_j` to `a`. Put `E^j_ab = {σ(e^j_ab(x), x) : x_j = b}`. For each `j` this is a system of Borel matrix units, and the `V_a` cover `X`.

*For large `j` the bad sets are small.* Let `f` be a Borel map on `X` with countably many values. Then the measure of the set of all `x` with `f(e^j_ab(x)) ≠ f(x)` for some `a` (and `b = x_j`) tends to 0 for `j -> ∞`, since `f` is equal, up to a set of small measure, to a map that depends only on finitely many coordinates. Let `B ∈ 𝔅`. We apply this to three maps. The first is the indicator function of `s(B)`. The second is `x -> θ(Bx)`. The third is `x -> (m, B(x)_1, ..., B(x)_m)`, where `m = m(x)` is the smallest number such that `x` and `B(x)` have the same coordinates after `m`. If all three have the same value at `x` and at `x' = e^j_ab(x)`, and `m(x) < j`, then `B(x') = e^j_ab(B(x))`. The arrows `(B E^j_ab) x` and `(E^j_ab B) x` have source `x`, the same range `B(x')`, and the same value `θ(Bx)` of `θ`, because `θ = 0` on `σ(R)`. So they are equal. If `x` and `x'` are not in `s(B)`, both sides are empty. If `x_j ≠ b`, both sides are empty too, as `B(x)_j = x_j` for `m(x) < j`. ∎

**Lemma 2 (many systems make one).** *Let `E^1, ..., E^m` be systems of matrix units of size `n`, made of compact open bisections, with defects `D_1, ..., D_m` for `𝔅`. Let `P_1, ..., P_m` be a partition of `X` into clopen sets. Then there is a system `E` of matrix units of size `n`, made of compact open bisections, whose defect `D` for `𝔅` satisfies*

    μ(D) <= sum over i of [ μ(P_i ∩ D_i) + n · (sum of μ{x ∈ P_i ∩ s(B) : B(x) ∉ P_i} over B ∈ 𝔅 and B = E^i_ab) ]

*for all `μ ∈ M(G)`.*

*Proof.* Let `P'_i` be the set of all `x ∈ V^i_1` such that `E^i_a1(x) ∈ P_i` for all `a`. Let `E_ab` be the union over `i` of `E^i_a1 P'_i E^i_1b`. These unions are disjoint, since the sets `P_i` are. So `E` is a system of matrix units. Let `x ∈ P_i \ D_i`, and let `x ∈ V^i_b`. Put `w_a = E^i_ab(x)`. Suppose that `w_a ∈ P_i` for all `a`, and that `B(w_a) ∈ P_i` whenever `w_a ∈ s(B)`, `B ∈ 𝔅`. Then `x` is not in `D`: if `x ∉ s(B)`, then no `w_a` is in `s(B)`. If `x ∈ s(B)`, then `y = B(x)` is in `V^i_b`, and the points `E^i_ab(y) = B(w_a)` are in `P_i`, so `E_ab` agrees with `E^i_ab` at `x` and at `y`. The other points of `P_i \ D_i` are counted by the second term, since the maps `E^i_ab` preserve `μ`. ∎

**Lemma 3 (one measure).** *Let `μ ∈ M(G)`. For all `n`, `δ > 0` and `𝔅` there is a system of matrix units of size `n`, made of compact open bisections, whose defect for `𝔅` has `μ`-measure less than `δ`.*

*Proof.* First let `μ` be ergodic. Take a Borel system `Ê` from Lemma 1. Let `η > 0`. There is a compact set `K ⊂ s(Ê_11)` such that all `Ê_a1 K` are compact and `μ(K) > 1/n - η`. Source and range are injective on the compact set `Ê_a1 K`. So this set has a neighbourhood `O_a` that is a compact open bisection. For `a = 1` we take `O_1 ⊂ X`. The sets `r(Ê_a1 K)` are compact and disjoint. So there is a clopen `W ⊃ K` in all `s(O_a)` such that the sets `r(O_a W)` are disjoint. Put `E_ab = O_a W O_b^(-1)`. Let `Y` be the union of the sets `r(Ê_a1 K)`. Then `μ(X \ Y) <= nη`, and on `Y` the bisections `E_ab` and `Ê_ab` agree. If `x ∈ Y` is bad for `E` and `B`, then it is bad for `Ê` and `B`, or `x ∈ s(B)` and `B(x) ∉ Y`. So the defect of `E` is small if `η` and the bad sets of `Ê` are small.

Now let `μ` be any invariant measure. There are only countably many systems made of compact open bisections. For each ergodic measure choose the first one, in some enumeration, whose defect is smaller than `δ/2`. By the ergodic decomposition this gives a partition of `X` into invariant Borel sets `I_1, I_2, ...`, up to a null set, with systems `E^1, E^2, ...` such that `μ(I_i ∩ D_i) <= (δ/2) μ(I_i)`. Finitely many of the `I_i` cover all but a small part. We approximate them in measure by the sets of a clopen partition `P_1, ..., P_m`. The `I_i` are invariant, so `P_i` is almost invariant under each given bisection. Lemma 2 gives one system. ∎

**Lemma 4 (all measures).** *Suppose that (U) holds or that `M(G)` has only finitely many extreme points. For all `n`, `δ > 0` and `𝔅` there is a system of matrix units of size `n`, made of compact open bisections, whose defect for `𝔅` has measure less than `δ` for all `μ ∈ M(G)`.*

*Proof.* If `M(G)` has `m` extreme points, apply Lemma 3 to their mean and `δ/m`. The defect has measure less than `δ` for each extreme point, so for all `μ`.

Now let (U) hold. *Finitely many systems.* For each `μ` Lemma 3 gives a system with defect smaller than `δ`. The defect is clopen, so this is true for all measures near `μ`. As `M(G)` is compact, there are systems `E^1, ..., E^m` such that each `μ ∈ M(G)` has an `i` with `μ(D_i) < δ`. Let `𝔅'` be the union of `𝔅` and all `E^i_ab`, and let `κ > 0`.

*Almost invariant weights.* We claim that there are locally constant functions `h_1, ..., h_m >= 0` with sum 1 such that

    Φ(h, μ) = sum over i of [ ∫ h_i 1_(D_i) dμ + (1/κ) (sum over B ∈ 𝔅' of ∫_(s(B)) |h_i(B(x)) - h_i(x)| dμ(x)) ]

is less than `2δ` for all `μ ∈ M(G)`. For fixed `h` the function `Φ` is affine and continuous in `μ`. For fixed `μ` it is convex in `h`. And `M(G)` is compact and convex. So by the minimax theorem of H. Kneser and K. Fan it is enough to find `h` for each single `μ`. For an ergodic measure choose the smallest `i` such that its value on `D_i` is less than `δ`. This gives a partition of `X` into invariant Borel sets `I_1, ..., I_m`, up to a null set, with `μ(I_i ∩ D_i) <= δ μ(I_i)`. Approximate the indicator functions of the `I_i` by those of a clopen partition.

*From weights to sets.* Let `H_i = h_1 + ... + h_i`, and let `ε > 0`. Take `U` from (U) for `𝔅'` and `ε`, with a partition `𝒞` on whose sets all `h_i`, all `1_(D_i)`, all `1_(s(B))` and all `h_i(B(x))`, `B ∈ 𝔅'`, are constant. We take the values of `U` in `[0,1)`. Let

    P_i = {x : H_(i-1)(x) <= U(x) < H_i(x)}.

This is a clopen partition. The first property of `U` gives that the sum of all `μ(P_i ∩ D_i)` is at most `2δ + mε`. Let `x ∈ s(B)`, and let `x` and `B(x)` be in different sets of the partition. Then `U(B(x))` and `U(x)` differ by more than `ε`, or the distance of `U(x)` from the interval between some `H_i(x)` and `H_i(B(x))`, `0 <= i <= m`, is at most `ε`. So the measure of the set of these `x` is at most `ε` plus the sum over `i` of `∫ |H_i(B(x)) - H_i(x)| dμ + 3ε`. This is at most `2mδκ + (3m + 5)ε`. We choose `κ` and then `ε` small. Lemma 2 gives a system with defect at most `3δ` for all `μ ∈ M(G)`. ∎

## Proof of Theorem 1

`A = C*_r(G)` is unital, separable, nuclear and simple, since `G` is amenable, minimal and effective. We verify the criterion of I. Hirshberg and J. Orovitz (*Tracially Z-absorbing C\*-algebras*, [arXiv:1208.2444](https://arxiv.org/abs/1208.2444), Definition 2.1 and Theorem 4.1). Let `n`, a finite set of elements of `A`, `ε > 0` and a nonzero positive `a_0 ∈ A` be given. We need a completely positive contractive order zero map `ψ: M_n -> A` that commutes with the finite set up to `ε`, with `1 - ψ(1) ≾ a_0`. The functions `1_B` for compact open bisections `B` span a dense subspace. So we may take `{1_B : B ∈ 𝔅}` for the finite set, where `𝔅` is finite and closed under inverses.

*The numbers.* By Brown, Clark and Sierakowski ([arXiv:1403.4959](https://arxiv.org/abs/1403.4959), Lemma 3.2) there is a nonempty clopen `U ⊂ X` with `1_U ≾ a_0`. As `G` is minimal and `M(G)` is compact, `u = min μ(U)` is positive. Let `ℓ > 2n^2/ε`. Let `δ > 0` with `(n + 1)(|𝔅| + 1)^ℓ δ < u`. Take the matrix units `E_ab` of Lemma 4 for `δ`.

*A slow function.* Let `D_0` be the defect of the system for `𝔅`. It is clopen, and `μ(D_0) < δ`. Let `D_(i+1)` be the union of `D_i` and all `B(D_i ∩ s(B))`, `B ∈ 𝔅`. Then `μ(D_i) < (|𝔅| + 1)^i δ`. Let

    f(x) = (number of i in {0, ..., ℓ-1} with x not in D_i) / ℓ.

Then `f = 0` on `D_0`, and `|f(B(x)) - f(x)| <= 1/ℓ` for `B ∈ 𝔅` and `x ∈ s(B)`. For `x ∈ V_b` let `F(x)` be the minimum of the numbers `f(E_ab(x))` over all `a`. Outside `V_1 ∪ ... ∪ V_n` let `F = 0`. Then `F` is continuous and `F(E_ab(x)) = F(x)`. So

    ψ(e_ab) = F 1_(E_ab)

defines an order zero map with `ψ(1) = F`.

*`F` is slow.* Let `x ∈ s(B)`, `B ∈ 𝔅`, `y = B(x)`, and `F(x) > 0`. Let `x ∈ V_b`. Then `x ∉ D_0`, so `x` is not bad for `B`. From `(B E_bb) x = (E_bb B) x` we get `y ∈ V_b`. For each `a` we get `E_ab(y) = B(E_ab(x))`. So `f(E_ab(y)) >= f(E_ab(x)) - 1/ℓ`, and `F(y) >= F(x) - 1/ℓ`. The same holds for `B^(-1)`. So `|F(y) - F(x)| <= 1/ℓ` in all cases.

*`ψ` is almost central.* The function `1_B ψ(e_ab)` lives on the arrows `(B E_ab) x`, with the value `F(x)`. The function `ψ(e_ab) 1_B` lives on the arrows `(E_ab B) x`, with the value `F(B(x))`. If `F(x) > 0`, the two arrows are the same, and the values differ by at most `1/ℓ`. If `F(x) = 0`, the first value is 0 and the second is at most `1/ℓ`. So the difference is a function with values of size at most `1/ℓ` that lives on the union of two bisections. Its norm is at most `2/ℓ`. For a contraction in `M_n` we get at most `2n^2/ℓ < ε`.

*The rest is small.* `W = {F < 1}` is clopen. It is contained in the union of `X \ (V_1 ∪ ... ∪ V_n) ⊂ D_0` and the sets `E_ba(D_(ℓ-1) ∩ V_a)`. For fixed `a` the sets `E_ba(D_(ℓ-1) ∩ V_a)`, `b = 1, ..., n`, all have the measure of `D_(ℓ-1) ∩ V_a`. So `μ(W) <= μ(D_0) + n μ(D_(ℓ-1)) < (n + 1)(|𝔅| + 1)^ℓ δ < u <= μ(U)` for all `μ ∈ M(G)`. By Liu, Ma and Wu (Theorem B) `W` is equivalent by compact open bisections to a subset of `U`. So `1 - ψ(1) <= 1_W ≾ 1_U ≾ a_0`. ∎

The bound on the nuclear dimension is due to J. Castillejos, S. Evington, A. Tikuisis, S. White and W. Winter (*Nuclear dimension of simple C\*-algebras*, 2021).

## Property (U) for k-graphs

**Lemma 5.** *Let `C*(Λ)` be simple, let `v` satisfy (b) of Theorem 2, and let `X`, the space of the infinite paths with range `v`, be infinite. Then the path groupoid `G` restricted to `X` has property (U).*

*Proof.* The map `g -> μ_g` is a bijection from the graph traces with `g(v) = 1` to `M(G)`. For `x ∈ X` and `a < b` let `m_(a,b)(x)` be the number of paths from `x(b1)` to `x(a1)` of degree `(b-a)1`. It does not decrease if `b` grows or `a` gets smaller.

*Many paths, for all measures at the same time.* By (b), `m_(0,b)(x) -> ∞` almost everywhere, for each `μ ∈ M(G)`. This holds for `m_(a,b)` too: let `F` be the equivalence relation given by the arrows of degree 0. By (b) almost all its classes are infinite. Let `λ` be a path of degree `a1` with range `v`. The class of `x ∈ Z(λ)` meets `Z(λ)` in `sup_b m_(a,b)(x)` points. A Borel set that meets infinite classes in finitely many points, but not in none, is a null set. So `sup_b m_(a,b) = ∞` almost everywhere on `Z(λ)`. The clopen sets `{m_(a,b) < R}` decrease for `b -> ∞`, and their measures tend to 0 for each `μ`. The functions `μ -> μ{m_(a,b) < R}` are continuous on the compact space `M(G)`. By Dini's theorem they tend to 0 uniformly.

*Signs.* Let `L` be a number, `J = {q ∈ Z^k : |q_i| <= L for all i}`. Choose `a_1 < b_1 < a_2 < b_2 < ... < a_N < b_N` with `a_1` and all `a_(r+1) - b_r` larger than `2L` and `b_r - a_r > 2L`. For each `r` and any two vertices `u, w` choose signs `ξ_r = ±1` on the paths of degree `(b_r - a_r)1` from `w` to `u`, half of them positive and half negative, up to one path. For `x ∈ X` and `q ∈ J` let

    X_(r,q)(x) = ξ_r( x(a_r 1 + q, b_r 1 + q) ).

Here `x(m,n)` is the part of `x` from `m` to `n`.

*Independence.* Let `𝒱` be the `σ`-algebra generated by the parts of `x` outside the blocks `β_r = x((a_r - L)1, (b_r + L)1)`: the part before the first block, the parts between two blocks, and the rest after the last block. If we replace each block by another path with the same range, source and degree, we get a path in `X` again, equivalent by an arrow of degree 0. So for each `μ ∈ M(G)`, given `𝒱`, the blocks are independent, and each is uniformly distributed on the finite set of the possible paths. So the vectors `X_r = (X_(r,q))_(q ∈ J)` are independent, given `𝒱`. Fix also the parts of the block before `a_r 1 + q` and after `b_r 1 + q`. Then the mean of `X_(r,q)` is at most 1 divided by the number of paths of degree `(b_r - a_r)1` with the same ends, and this number is at least `m_(a_r + L, b_r - L)(x)`. So if we choose `b_r` large enough after `a_r`, then for all `μ ∈ M(G)`

    ∫ |E[X_(r,q) | 𝒱]| dμ < 1/N   for all r and q.

*Limit.* Let `z = N^(-1/2) (X_1 + ... + X_N) ∈ R^J`, let `K` be the matrix `(1/N) (sum of X_r X_r^T)`, and let `K' = E[K | 𝒱]`. These matrices are positive semidefinite with diagonal 1. Let `η` be a standard Gaussian vector in `R^J`, independent of all else. *For each bounded continuous function `f` of a vector and a matrix, `E[f(z,K) | 𝒱] - E[f(K'^(1/2) η, K') | 𝒱]` tends to 0 in `L^1(μ)` for `N -> ∞`, uniformly in `μ ∈ M(G)`.* The means of the `X_r` change `z` by at most `N^(-1/2) |J|` in the mean. Given `𝒱`, the entries of `K - K'` have variance at most `1/N`. The matrices `K'` are in a compact set. If the claim were false, there would be a sequence of examples where `K'` converges, against the central limit theorem of Lindeberg for bounded independent vectors.

*A quadratic form.* For a probability `d` on `J` let `Δ` be the diagonal matrix of `d`. Let `C = Δ^(1/2) K Δ^(1/2)`, let `ρ > 0`, and put

    Q_d = <Δ^(1/2) z, (C + ρ)^(-1/2) Δ^(1/2) z> - Tr( C (C + ρ)^(-1/2) ).

This is a locally constant function on `X`. In the limit `z = K^(1/2) η`. Let `T = K^(1/2) Δ K^(1/2)`. Then `Q_d = <η, S η> - Tr S` with `S = T (T + ρ)^(-1/2)`. The Hilbert-Schmidt norm of `S - T^(1/2)` is at most `(|J| ρ)^(1/2)`. And `‖T^(1/2)‖_HS^2 = Tr T = sum of d(q) K_qq = 1`. So for small `ρ`:
- `|E exp(iθ Q_d)|` is the product of `(1 + 4θ^2 s^2)^(-1/4)` over the eigenvalues `s` of `S`. So it is at most `(1 + 4θ^2 ‖S‖_HS^2)^(-1/4) <= (1 + θ^2)^(-1/4)`.
- If `d'` is another probability on `J`, with `S'` and `T'`, then `E |Q_d - Q_d'|^2 = 2 ‖S - S'‖_HS^2`. By the inequality of Powers and Størmer `‖T^(1/2) - T'^(1/2)‖_HS^2 <= ‖T - T'‖_1 <= sum of |d(q) - d'(q)|`.

These bounds do not depend on `K`.

*The function `U`.* Let `𝔅`, `𝒞` and `ε` be given. We may assume that `𝒞` consists of cylinder sets `Z(λ)`, `λ ∈ vΛ^(t1)`. Each `B ∈ 𝔅` is a finite disjoint union of bisections on which the degree `p` is constant and `B(x)(n + p, n' + p) = x(n, n')` for all `n <= n'` larger than some bound, or the same with `-p`, depending on the convention for the degree. Let `P` be the largest coordinate that occurs. Let `d` be the uniform distribution on the cube of the `q` with `|q_i| <= L - P`. If `a_1` is large enough, then `X_(r,q)(B(x)) = X_(r,q+p)(x)` for `|q_i| <= L - P`. So `Q_d(B(x)) = Q_d'(x)`, where `d'` is `d` shifted by `p`. Put `U = θ Q_d / 2π` modulo 1. Let also `a_1 > t + 2L`. Then all sets in `𝒞` are in `𝒱`.

We choose the numbers in this order. First `θ` large. For `j ≠ 0` the bound `(1 + θ^2)^(-1/4)` holds for `exp(2πi j U)` in the limit, given `𝒱`. By the inequality of Erdős and Turán this gives the first property of `U`. Then `L` large, such that the sum of `|d - d'|` is small compared to `1/θ^2`. Then `ρ` small. This gives the second property in the limit. Then `N` large, such that both hold for all `μ ∈ M(G)`. ∎

## Proof of Theorem 2

If there is no graph trace, `C*(Λ)` is purely infinite, by Theorem 2 of the page `k-graph-algebras-with-null-periodic-paths`. This uses the same preprint. Let there be a graph trace, and let `v` be a vertex, in case (b) the vertex from there. If the space `X` of the infinite paths with range `v` is finite, the corner at `v` is a matrix algebra. Otherwise let `G` be the path groupoid restricted to `X`. It is amenable, and it is minimal and effective since `C*(Λ)` is simple. Its degree map `c: G -> Z^k` is continuous, and an arrow of degree 0 with the same range and source is a unit. The extreme points of `M(G)` belong to the extreme graph traces. So Theorem 1 applies to the corner at `v`, in case (b) by Lemma 5, and `C*(Λ)` is stably isomorphic to this corner. Path groupoids are amenable, so the UCT holds. This gives the classification. ∎

## Proof of Theorem 3

`Λ` is cofinal, so each graph trace `g` is positive at each vertex. And each vertex is the range of a path that is not periodic.

*Cycles have no entrance.* Let `λ ∈ vΛ^q v` with `q ≠ 0`. From `g(v) = sum of g(s(ν)) over ν ∈ vΛ^q` we get `vΛ^q = {λ}`. So each infinite path with range `v` is `λ λ λ ...` in the direction `q`. If both coordinates of `q` are positive, there is only one such path, and it is periodic. This is impossible. So let `q = (a,0)`; the other case is the same. We call edges of degree (1,0) red and those of degree (0,1) blue.

**Part 1.** Let `v` be as above. It is enough to treat the corner at this `v`: if it is a limit of circle algebras, so are the other corners, since they are stably isomorphic to it and are unital and hereditary in its stabilization.

*All vertices below `v` are on red cycles.* Let `w` be the source of a path `β` with range `v`. We can write `β` as a red path followed by a blue path. The red path is the beginning of a power of `λ`, so its source is again on a red cycle of degree `(a,0)`. So we may assume that `β` is blue, of degree `(0,j)`. For each `β_1 ∈ vΛ^(0,j)` and each red path `κ` of degree `(a,0)` with range `s(β_1)` we have `β_1 κ = λ β'` with `β' ∈ vΛ^(0,j)`, because `λ` is the only path in `vΛ^(a,0)`. In the other direction, each `β'` gives exactly one pair `(β_1, κ)`. So `β' -> β_1` is a map from the finite set `vΛ^(0,j)` onto itself. So it is a bijection, and for each `β_1` there is only one `κ`. It goes from the source of `β'` to the source of `β_1`. If we iterate this, we come back to `β` after some steps. So `w` is on a red cycle. By the first remark, `w` is the range of exactly one red edge.

So below `v` the red graph is a disjoint union of cycles. We call them *circles*.

*No blue path of positive length goes from a circle to the same circle.* Otherwise a red path in the circle closes it to a cycle at some vertex `u`. Its degree has a positive second coordinate. There is also a red cycle at `u`. The product of the two has a degree with two positive coordinates. We saw that this is impossible.

*Finite sets of circles.* Let `S` be a finite set of circles that contains the circle of `v`. A blue path with range `v` *leaves* `S` if its source is on a circle not in `S`, and all its vertices before are on circles in `S`. A blue path meets each circle at most once. So there are finitely many paths that leave `S`, each infinite blue path with range `v` begins with exactly one of them, and the sum of the projections `s_μ s_μ*` over the paths `μ` that leave `S` is `p_v`. Let `A_S` be the span of all `s_μ s_κ s_κ'* s_ν*`, where `μ, ν` leave `S` and `κ, κ'` are red paths with the same source. If `μ ≠ ν` leave `S`, none of them is the beginning of the other, so `s_μ* s_ν = 0`. So `A_S` is a \*-algebra. Its closure is the sum, over the circles `C` that are reached, of corners of matrix algebras over the graph algebra of `C`, and this is a matrix algebra over `C(T)`. The corner is given by a sum of vertex projections. So the closure is a finite sum of matrix algebras over `C(T)`.

*They increase and are dense.* Let `S ⊂ S'`. If `κ` is red with source `u`, then `s_κ` is the sum of `s_κ s_η s_η*` over the blue paths `η` with range `u` that leave `S'`; if `u` is not on a circle in `S'`, take `η = u`. Write `κ η = η' κ''` with `η'` blue and `κ''` red. Then `η'` meets the same circles as `η`, and `μ η'` leaves `S'`. So `A_S ⊂ A_S'`. Each element `s_α s_β*` of the corner at `v` can be written with `α = μ κ`, `β = ν κ'`, `μ, ν` blue and `κ, κ'` red. It is in `A_S` for the set `S` of the circles that `μ` or `ν` meets before its source. (If `μ = ν = v`, then `S` is empty, and `A_S` is the graph algebra of the circle of `v`, cut by `p_v`.) So the union of all `A_S` is dense. ∎

**Part 2.** Let `G` be the path groupoid on the paths with range `v`, and let `μ` be ergodic. As in Lemma 1 the periods of almost every path are one subgroup `H` of `Z^2`. If `H` contains `q >= 0`, `q ≠ 0`, then there are a path `x` and an `m` with `σ^(m+q) x = σ^m x`. So `x(m) = x(m+q)`, and `Λ` has a cycle. So this does not happen. A subgroup of rank 2 has finite index and contains some `(N,0)`. So `H` has rank at most 1, and a generator has one positive and one negative coordinate. ∎

## What was known

- D. Pask, I. Raeburn, M. Rørdam and A. Sims ([arXiv:math/0512254](https://arxiv.org/abs/math/0512254), 2005): rank-2 Bratteli diagrams give limits of circle algebras. Part 1 of Theorem 3 uses their picture. That all vertices below a cycle without entrance are on cycles is due to D. G. Evans and A. Sims ([arXiv:1112.4549](https://arxiv.org/abs/1112.4549), Lemmas 5.5 and 5.6, for all row-finite `k`-graphs, with the same bijection), and that no other path returns to its cycle is in their proof of Corollary 5.7. What we add is the limit of the algebras `A_S`.
- *The Gaussian quadratic form* in Lemma 5 is not our idea. It comes from E. Gardella ([arXiv:2611.00995](https://arxiv.org/abs/2611.00995), October 2026, Proposition 4.1), who takes it from a preprint of OpenAI (*Equivariant Jiang-Su Stability for Amenable Actions in the Unital Stably Finite Case*, 5 October 2026). There a group acts on a unital `Z`-absorbing algebra, and the group or the action is amenable, and the independent copies come from `Z`. Here they come from blocks of the path, and all functions commute, so the ordinary central limit theorem is enough. `C*(Λ)` is stably a crossed product of an AF algebra by `Z^k`, but this AF algebra is in general neither simple nor unital. So we do not see how to quote their theorem.
- *Almost invariant weights* as in Lemma 4 are called weak complemented partitions of unity. X. Lu ([arXiv:2612.10141](https://arxiv.org/abs/2612.10141), December 2026, Theorem A) has them for all étale groupoids with compact unit space and an invariant measure, and so for actions G. Kopsacheilis, H. Liao, A. Tikuisis and A. Vaccaro. The step from weights to sets is also theirs. For principal groupoids Lu connects a property like (U) with tracial `Z`-stability.
- Y. Sato ([arXiv:1612.08529](https://arxiv.org/abs/1612.08529)): crossed products of simple `Z`-absorbing algebras by amenable groups absorb `Z` under a restriction on the traces, with no condition on outerness.
- E. Gardella, S. Geffen, R. Gesing, G. Kopsacheilis and P. Naryshkin ([arXiv:2405.04343](https://arxiv.org/abs/2405.04343)) treat actions that are topologically free but not essentially free, and note that almost finiteness in measure implies essential freeness. So towers in the usual sense cannot exist for the groupoids here with isotropy of positive measure. The matrix units of Lemma 4 are not such towers: they do not say how the arrows of `𝔅` act inside a tower.
- C. Liu, X. Ma and J. Wu: comparison without any condition on the isotropy.

We found no earlier answer in a few web searches. MathSciNet and zbMATH were not searched.

## Where it stops

- *When (b) fails and there are infinitely many extreme graph traces.* Then for some measure almost every path, on some invariant set, is equivalent to only finitely many paths by arrows of degree 0, and the blocks in Lemma 5 carry no free signs. An example of such behaviour, for a 1-graph: vertices `v_0, v_1, ...`, and from `v_(n+1)` to `v_n` one path of length 1 and one of length `1 + 2^n`. Different paths to the same vertex have different lengths. One could take signs from the choice of the length. But this moves all later blocks by an unbounded amount, and the vectors `X_r` are no longer shifted by a small `p`.
- By S. Evington and others ([arXiv:2610.09390](https://arxiv.org/abs/2610.09390), Theorem A) it would be enough to show for the rest that the Cuntz semigroup is almost unperforated.
- *A principal extension.* On the page `k-graph-algebras-with-null-periodic-paths` a principal extension `Y -> X` is used, which is one-to-one almost everywhere for all `μ` at the same time, and Dini's theorem brings the towers back to `X`. With isotropy of positive measure the clopen sets of `Y` give sets in `X` whose measure is only semicontinuous in `μ`. Dini's theorem does not apply where measures with trivial isotropy converge to a measure with periods.
- *Groups that are not abelian.* The proof of Lemma 1 uses that conjugation does not change the degree of an isotropy arrow.
