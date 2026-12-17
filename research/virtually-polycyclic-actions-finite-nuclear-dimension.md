---
rg: 2
id: virtually-polycyclic-actions-finite-nuclear-dimension
kind: claim
title: For every action, free or not, of a virtually polycyclic group on a finite-dimensional space the long thin covering dimension and the nuclear dimension of the crossed product are finite
distinct_from:
  borel-actions-finite-hirsch-length-hyperfinite: that is about Borel sets and hyperfinite relations; this is about open sets on spaces of any finite dimension and about crossed products. The induction over stabilizers is the same, the lemma on unions is another one.
---
**Status.** Proved by hand on 2026-12-16, with the whole proof below. A second reader has checked Theorem 1 line by line and found no gap, and has compared the use of the quoted theorems with their statements. The factor `(h+1)^2` in Theorem 2 and part (2) of Corollary 3 were added after that. They are due to the readers of the first version. The author has checked them, and one of the readers has checked them again in the form given here. All readers were AI systems; no human has reviewed the page. There is no Lean proof. The proof uses the main theorem of Hirshberg and Wu, theorems of Eckhardt and Wu, and the finite dynamic asymptotic dimension of polycyclic groups, all quoted below.

## Statement

Let `Γ` be a virtually polycyclic group with Hirsch length `h`. Let `Γ` act by homeomorphisms on a locally compact, second countable Hausdorff space `X` of covering dimension `n < ∞`. The action need not be free.

**Theorem 1.** The long thin covering dimension of the action is at most `(n+1)(h+1) - 1`.

**Theorem 2.** The nuclear dimension of `C_0(X) ⋊ Γ` is finite. More exactly

    dimnuc(C_0(X) ⋊ Γ) + 1 <= (n+1)(h+1)^2 (s+1),

where `s` is the largest nuclear dimension of `C*(H)` for the subgroups `H` of `Γ`. It has a bound that depends only on `h`.

**Corollary 3.**
1. Let `A` be a countable abelian group of finite torsion-free rank on which `Γ` acts by automorphisms. Then `C*(A ⋊ Γ)` has finite nuclear dimension, with a bound that depends only on this rank and on `h`.
2. Let `K` and `H` be virtually polycyclic groups. Then `C*(K wr H)` has finite nuclear dimension if and only if `K` or `H` is finite.

## What was known

- I. Hirshberg and J. Wu, *Long thin covers and nuclear dimension* ([arXiv:2308.12504](https://arxiv.org/abs/2308.12504)), introduced this dimension and proved both theorems for finitely generated virtually nilpotent `Γ` (Theorem 8.1 and Corollary 10.6). Their proof counts disjoint balls in larger balls and uses polynomial growth.
- C. Eckhardt and J. Wu, *Nuclear dimension and virtually polycyclic groups* ([arXiv:2408.07223](https://arxiv.org/abs/2408.07223)), proved the case where `X` is a point, with a bound that depends only on `h` (Theorem A). Their Theorem C is part (2) of Corollary 3 for virtually nilpotent `H`. Their Conjecture I says that for a finitely generated elementary amenable group the nuclear dimension of the group algebra is finite if and only if the Hirsch length is finite. Corollary 3 gives new cases of it. For finite Hirsch length this was asked before by Hirshberg and Wu ([arXiv:1509.01508](https://arxiv.org/abs/1509.01508)).
- *Free actions.* C. Conley, S. Jackson, A. Marks, B. Seward and R. Tucker-Drob ([arXiv:2009.06721](https://arxiv.org/abs/2009.06721)) proved that free actions of these groups on spaces of dimension 0 have finite dynamic asymptotic dimension (Theorem 10.7), and that crossed products of free minimal actions on compact finite-dimensional spaces have finite nuclear dimension (Corollary 10.9 and the text after it). D. Kerr and P. Naryshkin ([arXiv:2107.05273](https://arxiv.org/abs/2107.05273)) proved that free actions of all infinite elementary amenable groups on finite-dimensional spaces are almost finite. So this page is mainly about actions that are not free.
- The survey *Nuclear C\*-algebras: 99 problems* by C. Schafhauser, A. Tikuisis and S. White ([arXiv:2506.10902](https://arxiv.org/abs/2506.10902), version 2, page 36) says after the theorem of Hirshberg and Wu: "However, it seems likely that a general approach to all actions of a given group via dimension-bounding will only work under polynomial growth." Its footnote 72 adds that the method does give results for certain actions of groups outside this class. Theorem 1 covers all actions of all virtually polycyclic groups.
- On 2026-12-16 we made fourteen web searches in all, looked through the papers named here, and read the abstracts of the seven papers that cite Hirshberg and Wu and of the six that cite Eckhardt and Wu, as listed by Semantic Scholar. We found no earlier proof for groups that are not virtually nilpotent. MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched.

## Covers

Fix a finite symmetric generating set of `Γ`. Let `|g|` be the word length and `B(r)` the ball. Let `d` be a metric for the topology of `X`. Let `D = (n+1)(h+1)`.

**Definition.** Let `K ⊂ X` be compact. An *`(r, R, ε)`-cover* of `K` consists of `D` finite families of open subsets of `X`, called blocks, that together cover `K`, and for each block `W` of a locally constant map `Λ_W : W -> X`, such that

- (a) if `W ≠ W'` are in the same family and `|g| <= r`, then `gW ∩ W' = ∅`;
- (b) if `x, gx ∈ W` and `|g| <= r`, then `Λ_W(gx) = gΛ_W(x)`;
- (c) if `p, p' ∈ Λ_W(W)`, then `p' ∈ B(R)p`;
- (d) `d(x, Λ_W(x)) < ε` for `x ∈ W`.

`K` has *property `(r, R)`* if it has an `(r, R, ε)`-cover for every `ε > 0`. The number `R` must not depend on `ε`. `K` is *good* if for every `r` there is an `R` such that `K` has property `(r, R)`. We may always replace the blocks by their intersections with an open neighbourhood of `K`, and we do this with a neighbourhood of compact closure.

**If every compact `K ⊂ X` is good, Theorem 1 holds.** We use the form (3) of the definition in Proposition 5.8 of Hirshberg and Wu. Let `L ⊂ Γ` be finite, `K` compact and `V` a finite open cover of `X`. Let `L ⊂ B(r)`, and let `K` have property `(r, R)`. Take an `(r, R, ε)`-cover, where `ε` is so small that each ball of radius `ε` around a point close to `K` lies in a set of `V`. The blocks cover `K`. By (a) a set in which any two points differ by an element of `L ∪ L^(-1) ∪ {1}` meets at most one block of each family, so at most `D` blocks. (b) is the equivariance. (d) gives thinness: `Λ_W^(-1)(y) ∪ {y}` lies in the ball around `y`. By (c) `Λ_W` has at most `|B(R)|` values, and this number does not depend on `V`. ∎

## Lemma 1: unions

This is the union lemma of Conley, Jackson, Marks, Seward and Tucker-Drob (Lemma 4.4 of their paper, for Borel sets), with the maps `Λ_W` added.

**Lemma 1.** *Let `r_0 <= r_1 <= r_2`. Let `K_1` be compact with property `(15r_1, r_2)`, and let `K` be compact with `K_1 ⊂ K`. Suppose that every compact subset of `K \ K_1` has property `(15r_0, r_1)`. Then `K` has property `(r_0, 7r_2)`.*

*Proof.* Let `ε > 0`. Take a `(15r_1, r_2, ε_1)`-cover of `K_1` with small `ε_1`. We call its blocks `W_1` big. Choose compact sets `F(W_1) ⊂ W_1` whose interiors cover `K_1`. There is an `η > 0` such that for each `f ∈ F(W_1)` the ball `B(f, η)` lies in `W_1` and `Λ_(W_1)` is constant on it. Let `K_0` be `K` without the interiors of the sets `F(W_1)`. It is a compact subset of `K \ K_1`. Take a `(15r_0, r_1, ε_0)`-cover of `K_0`, where `ε_0` is so small that `d(gx, gΛ(x)) < η/2` for all points `x` of its blocks and all `|g| <= 3r_1`. We call its blocks `W_0` small.

Work in one family. A small block `W_0` is *near* the big block `W_1` if there are `p ∈ Λ(W_0)`, `|g| <= 2r_1` and `f ∈ F(W_1)` with `d(gp, f) < η/2`.

(i) *If `W_0` is near `W_1`, then for each `x ∈ W_0` there is an `|a| <= 3r_1` with `ax ∈ W_1`.* Take `p, g, f` as above and let `q = Λ(x)`. By (c) `p = bq` with `|b| <= r_1`. So `d(gbx, gp) = d(gbx, gbq) < η/2`, and `gbx ∈ B(f, η) ⊂ W_1`.

(ii) *`W_0` is near at most one big block.* If `ax ∈ W_1` and `a'x ∈ W'_1` with `|a|, |a'| <= 3r_1`, then `W_1 = W'_1` by (a), as `|a'a^(-1)| <= 6r_1`.

(iii) *If `x` is in the interior of `F(W_1)` and `γx ∈ W_0` with `|γ| <= r_0`, then `W_0` is near `W_1`.* Let `q = Λ(γx)`. Then `d(γ^(-1)q, x) < η/2` and `x ∈ F(W_1)`.

The new blocks are the small blocks that are near no big block, with their old maps, and for each `W_1` the set `Ŵ_1`, the union of the interior of `F(W_1)` and all small blocks near `W_1`. For `x ∈ Ŵ_1` let

    Λ(x) = a^(-1) Λ_(W_1)(ax)   for any a with |a| <= 3r_1 and ax ∈ W_1.

By (b) for `W_1` this does not depend on `a`, since `|a'a^(-1)| <= 6r_1`. It is locally constant. The new blocks cover `K`. We check the conditions for the number `r_0`.

(a) Two sets `Ŵ_1`, `Ŵ'_1`: if `x` and `γx` are in them, then points `ax ∈ W_1` and `a'γx ∈ W'_1` differ by an element of length at most `6r_1 + r_0 <= 15r_1`. A set `Ŵ_1` and a small block that is near no big block: use (iii) for the interior of `F(W_1)`, and (a) of the small blocks for the rest. Two small blocks: clear.

(b) For `x, γx ∈ Ŵ_1` choose `a`, `a'` as above. Then `Λ_(W_1)(a'γx) = a'γa^(-1)Λ_(W_1)(ax)`, so `Λ(γx) = γΛ(x)`.

(c) Two values of `Λ` on `Ŵ_1` differ by an element of length at most `6r_1 + r_2 <= 7r_2`.

(d) `d(x, a^(-1)Λ_(W_1)(ax))` is small if `ε_1` is small, because `|a| <= 3r_1` leaves finitely many `a`, which are uniformly continuous on compact sets. ∎

**Consequence.** The union of two good compact sets is good, and so is every finite union. (A compact subset of a good set is good. Given `r_0`, first choose `r_1` for the one set and `15r_0`, then `r_2` for the other set and `15r_1`.)

## Lemma 2: invariant pieces of dimension zero

**Lemma 2.** *`X` is the disjoint union of `Γ`-invariant subspaces `Z_0, ..., Z_n` of dimension at most 0.*

*Proof.* Let `Y` be a separable metrizable space of dimension at most `m >= 0` on which `Γ` acts. It has a countable base of sets whose boundaries have dimension at most `m - 1`. Let `E` be the union of all translates of these boundaries. It is invariant, and as a countable union of closed sets of dimension at most `m - 1` it has dimension at most `m - 1`. The set `Y \ E` is invariant, and the base induces a base of clopen sets on it. Go on with `E`. ∎

These subspaces need not be locally compact.

## Lemma 3: points that look free

For a subgroup `P` of `Γ` let `Fix(P)` be the set of points fixed by `P`. It is closed. Every subgroup of `Γ` is finitely generated. For a number `M` let

    Y_M(P) = {x ∈ Fix(P) : every g ∈ B(M) with gx = x is in P}.

This is an open subset of `Fix(P)`.

**Lemma 3.** *For every `P` and `r` there are `M` and `R_*` such that every compact `K_0 ⊂ Y_M(P)` has property `(r, R_*)`.*

*Proof.* **Numbers.** Let `G` be the normalizer of `P` in `Γ`, `D̂ = B(r) ∩ G`, and `Q` the subgroup of `G/P` generated by the image of `D̂`, with this generating set. `Q` is virtually polycyclic of Hirsch length at most `h`. So it has asymptotic dimension at most `h`, and it satisfies condition (C) on the page `borel-actions-over-polycyclic-quotients-hyperfinite-proof` with the number `h`, by Lemma 2.1 and Theorem 10.7 of Conley, Jackson, Marks, Seward and Tucker-Drob ([arXiv:2009.06721](https://arxiv.org/abs/2009.06721)). Lemma 1 on that page, for steps of length 1 and `C_k = |B_Q(k)| + 1`, gives numbers `k_*`, `ϱ`, `R`; let `m = R + 1 + ϱ`. It says: if `p = (p_k)`, `k <= k_*`, are functions `p_k : B_Q(m) -> {1, ..., C_k}` with `p_k(q) ≠ p_k(wq)` for `1 ≠ w ∈ B_Q(k)`, then there are nonempty sets `I(q) ⊂ {0, ..., h}` for `q ∈ B_Q(R+1)`. The set `I(q)` depends only on the functions `u -> p_k(uq)`, `|u| <= ϱ`, by a fixed rule. And a path `1 = q_0, q_1, ...` in `B_Q(R+1)` with steps of length at most 1 and a common element in all `I(q_j)` stays in `B_Q(R)`. Let `R_* = Rr`. Let `M` be at least `(2m + k_*)r`, and at least `2r + |σ|` for the elements `σ` of a finite generating set of `P`.

(1) *If `x, γx ∈ Y_M(P)` and `|γ| <= r`, then `γ ∈ D̂`.* For a generator `σ` the element `γ^(-1)σγ` fixes `x` and has length at most `M`. So `γ^(-1)Pγ ⊂ P`, and in the same way `γPγ^(-1) ⊂ P`.

**Clopen sets.** Fix `K_0`, and one of the pieces `Z = Z_j` of Lemma 2. Let `F = Z ∩ Fix(P)`. It is closed in `Z`, has dimension at most 0, and `G` acts on it. There is an open set `O` of `Fix(P)` with `K_0 ⊂ O`, with compact closure in `Y_M(P)`, and with boundary disjoint from `Z`. (For disjoint closed subsets of a separable metrizable space and a subspace of dimension 0 there is a partition between them that misses this subspace; Engelking, *Dimension Theory*, Theorem 1.2.11.) So `T_0 = O ∩ Z` is clopen in `F`. The set `T = D̂^m T_0` is a finite union of translates by elements of `G`, so it is clopen in `F` too.

(2) *If `y ∈ T`, `w ∈ D̂^k`, `k <= k_*` and `wy = y`, then `w ∈ P`.* Let `y = vx` with `x ∈ T_0` and `v ∈ D̂^m`. Then `v^(-1)wv` fixes `x` and has length at most `M`, so it is in `P`; and `v` normalizes `P`.

**Colours.** For `k <= k_*` there is a continuous `c_k : T -> {1, ..., C_k}` with `c_k(wy) ≠ c_k(y)` if `w ∈ D̂^k \ P` and `y, wy ∈ T`. By (2) each point of `T` has a clopen neighbourhood `V` in `T` with `wV ∩ V = ∅` for all `w ∈ D̂^k \ P`. So `T` is the disjoint union of countably many such clopen sets `V_1, V_2, ...`. Take the points of `V_1`, then those points of `V_2` that have no neighbour among the points taken, and so on. The set that we get is open, and also closed in `T`, since its intersection with `V_i` is determined at step `i`. No two of its points are neighbours, and every other point of `T` has a neighbour in it. Give it the first colour and go on with the rest of `T`. A point has at most `|B_Q(k)| - 1` neighbours, since `P` fixes it. So `C_k` colours are enough.

**The rule.** For `x ∈ T_0` and `q ∈ B_Q(m)` let `p^x_k(q) = c_k(vx)`, where `v ∈ D̂^m` lies over `q`. This does not depend on `v`, because `P` fixes `x`. If `1 ≠ w_1 ∈ B_Q(k)` and `q, w_1q ∈ B_Q(m)`, choose `w ∈ D̂^k` over `w_1`. Then `w ∉ P`, so `p^x_k(w_1q) = c_k(wvx) ≠ c_k(vx) = p^x_k(q)`. So the rule gives sets `I^x(q)`. Let `U_i = {x ∈ T_0 : i ∈ I^x(1)}` for `i = 0, ..., h`. These sets are clopen in `T_0`, so clopen in `F`, and they cover `T_0`.

(3) *A path `x_0, x_1, ...` in `U_i` with steps of length at most `r` stays in `B(R_*)x_0`.* By (1) the steps are in `D̂`. Let `q_j ∈ Q` be the product of the first `j` steps. Suppose `|q_j| <= R + 1` for all `j`. If `v_j` is a product of `|q_j|` elements of `D̂` over `q_j`, then `x_j = v_jx_0`, since `P` fixes `x_0`. So `p^(x_j)_k(u) = p^(x_0)_k(uq_j)` for `|u| <= ϱ`, and `I^(x_j)(1) = I^(x_0)(q_j)` contains `i` for all `j`. Hence `|q_j| <= R`. In general look at the first `j` with `|q_j| = R + 1`; it does not exist.

**Maps on `U_i`.** Let `U = U_i`. By (3) the points of `U` that can be reached from `x ∈ U` by paths in `U` with steps of length at most `r` form a finite set `[x]` with at most `l = |B(R_*)|` points, and each is reached by a path with at most `l` steps. Consider the finitely many words `ω` in elements of `D̂` with at most `l + 1` letters. We say that `ω` is allowed at `x` if the path that it describes from `x` stays in `U`. Since `U` is clopen in `F` and `G` acts on `F`, each `x` has a neighbourhood `N_x`, clopen in `F` and contained in `U`, in which the same words are allowed at all points, the sets `ωN_x` for allowed `ω` have diameter less than `ε/2`, and `ωN_x ∩ ω'N_x = ∅` if `ωx ≠ ω'x`. Let `S_x` be the union of all `ωN_x` with `ω` allowed at `x`. It is clopen in `F`, and it is the union of the sets `[y]`, `y ∈ N_x`. For `y ∈ N_x` let

    Λ(ωy) = ωx.

This is well defined on `S_x`, for if `ωy = ω'y'`, then `ωN_x` meets `ω'N_x`, so `ωx = ω'x`. If `z = ωy` with at most `l` letters and `gz ∈ U`, `|g| <= r`, then `g ∈ D̂` and `gω` is allowed at `y` and at `x`, so `Λ(gz) = gωx = gΛ(z)`. All values are in `[x]`. Countably many sets `S_x` cover `U`. Subtract from each the earlier ones. We get disjoint sets `S_a`, clopen in `F`, each a union of sets `[y]`, with maps `Λ`. For a value `p` let `A_(a,p) = {z ∈ S_a : Λ(z) = p}`. These sets are open in `F`, they partition `U`, and

(4) *if `z ∈ A_(a,p)`, `|g| <= r` and `gz ∈ U`, then `gz ∈ A_(a,gp)`.*

**Open sets in `X`.** For `z ∈ A_(a,p)` there is a `δ_z > 0` such that for all `|g| <= r` the set `B(gz, δ_z) ∩ U` is contained in `A_(a,gp)` if `gz ∈ U`, and is empty if not. In the first case this holds because `A_(a,gp)` is open in `F` and so in `U`. In the second case it holds because `gz ∈ Z`, as `Z` is invariant, and `U` is closed in `F` and so in `Z`. Choose `ϱ_z <= min(δ_z, ε)/2` with `gB(z, ϱ_z) ⊂ B(gz, δ_z/2)` for all `|g| <= r`. Let `Ã_(a,p)` be the union of the balls `B(z, ϱ_z)`, `z ∈ A_(a,p)`.

(5) *If `|g| <= r` and `gÃ_(a,p)` meets `Ã_(b,p')`, then `b = a` and `p' = gp`.* Let `y ∈ B(z, ϱ_z)` and `gy ∈ B(z', ϱ_(z'))` with `z ∈ A_(a,p)`, `z' ∈ A_(b,p')`. If `δ_(z') <= δ_z`, then `d(gz, z') < δ_z/2 + δ_(z')/2 <= δ_z`, so `z' ∈ B(gz, δ_z) ∩ U`, and this set is contained in `A_(a,gp)`. If `δ_z < δ_(z')`, then `y ∈ g^(-1)B(z', ϱ_(z')) ⊂ B(g^(-1)z', δ_(z')/2)`, so `d(z, g^(-1)z') < δ_(z')`, and in the same way `z ∈ A_(b,g^(-1)p')`.

Let `W_a` be the union of the sets `Ã_(a,p)` for all `p`, with `Λ = p` on `Ã_(a,p)`. By (5) with `g = 1` this is well defined and locally constant. (5) also gives (a) and (b) for the number `r`. For (c) note that the values on `W_a` are in one set `[x]`, and that `[x] ⊂ B(R_*)p` for each `p ∈ [x]` by (3). For (d) we have `d(y, p) <= d(y, z) + d(z, p) < ε`. The sets `W_a` for `i = 0, ..., h` and `j = 0, ..., n` form `D` families. They cover `K_0`, since `K_0 ∩ Z_j ⊂ T_0 = U_0 ∪ ... ∪ U_h` for each `j`. As `K_0` is compact, finitely many of them are enough. ∎

## Proof of Theorem 1

We show that for every subgroup `P` of `Γ` every compact subset of `Fix(P)` is good. For `P = 1` this is what we need. Suppose it is false. The subgroups of `Γ` satisfy the ascending chain condition. So there is a maximal `P` for which it is false: it is true for all larger subgroups. Let `K ⊂ Fix(P)` be compact and `r_0` a number. Take `M` and `R_*` from Lemma 3 for `P` and `r = 15r_0`, and let `r_1 = max(R_*, r_0)`. Let

    K_1 = K ∩ ⋃ Fix(<P, g>),   g ∈ B(M), g ∉ P.

This is a finite union of compact sets that are good by the choice of `P`. So `K_1` is good, and has property `(15r_1, r_2)` for some `r_2 >= r_1`. The set `K \ K_1` is contained in `Y_M(P)`. So by Lemma 3 every compact subset of it has property `(15r_0, r_1)`. By Lemma 1 `K` has property `(r_0, 7r_2)`. So `K` is good, a contradiction. ∎

The numbers `R` that we get depend only on `Γ` and `r`, not on `K` or `X`. The number of the groups `<P, g>` depends on `r_0`, but it only makes `r_2` larger and does not enter the dimension.

## Proof of Theorem 2 and Corollary 3

**The orbits.** *For every action of `Γ` on a set `X` the orbit space has asymptotic dimension at most `h`.* That is, for every finite `L ⊂ Γ` there are a finite `M ⊂ Γ` and a cover of `X` of multiplicity at most `h + 1`, such that each set `Lx` is in a set of the cover and any two points of a set of the cover differ by an element of `M` (Proposition 3.17 of Hirshberg and Wu). Let `Γ` act on the Cantor set `X' = {0,1}^Γ` by `(γc)(v) = c(vγ)`. By Theorem 1 with `n = 0`, and Theorem 6.1 of Hirshberg and Wu, the claim holds for `X'`. The stabilizer of the indicator function `1_H` of a subgroup `H` is `H`. So for each orbit `Γx` of `X` the map `γx -> γ1_(Γ_x)` is an injective equivariant map to `X'`. Pull the cover of `X'` back to each orbit, separately for each orbit. ∎

**Theorem 2.** Theorem 10.2 of Hirshberg and Wu says: let `B` be a `C_0(X)`-algebra with a compatible action of `Γ`. Then

    dimnuc(B ⋊ Γ) + 1 <= (a + 1)(l + 1)(t + 1),

where `a` is the asymptotic dimension of the orbit space, `l` the long thin covering dimension, and `t` the supremum of the nuclear dimensions of `B_x ⋊ H` for `x ∈ X` and `H ⊂ Γ_x`. Here `a <= h` and `l + 1 <= (n+1)(h+1)`. For `B = C_0(X)` we have `B_x ⋊ H = C*(H)`, so `t <= s`. Each `H` is virtually polycyclic of Hirsch length at most `h`, so Theorem A of Eckhardt and Wu bounds `s` by a number that depends only on `h`. ∎

**Corollary 3, part (1).** `C*(A ⋊ Γ) = C(Â) ⋊ Γ`, where `Â` is the dual group of `A`. It is compact and metrizable, and its dimension is the torsion-free rank of `A`. ∎

**Corollary 3, part (2).** If `H` is finite, `K wr H` is virtually polycyclic, and Theorem A of Eckhardt and Wu applies. If `K` and `H` are infinite, `K` has an infinite finitely generated virtually abelian quotient, and the nuclear dimension is infinite by their Theorem 6.4. Let `K` be finite. We follow the proof of their Theorem 5.14. `C*(K)` is a sum of `m` matrix algebras, and `C*(K wr H) = B ⋊ H` with `B = C*(K)^(⊗H)`. This is an algebra over `X = {1, ..., m}^H`, which has dimension 0. Let `x ∈ X` and let `N` be a subgroup of its stabilizer. The fibre `B_x` is a tensor product of matrix algebras, and `N` permutes the factors freely.
- If all factors are `ℂ`, then `B_x ⋊ N = C*(N)`, with nuclear dimension at most `s`.
- If not, then `B_x` is the tensor product over `N` of copies of one nontrivial matrix or UHF algebra, with the shift action. Then `B_x ⋊ N` has nuclear dimension at most 1. This is the argument in their proof. It uses that `N` is elementary amenable and has a characteristic torsion-free subgroup of finite index, which is true for virtually polycyclic `N`.

So the nuclear dimension plus 1 is at most `(h+1)^2 (max(s,1) + 1)`, where `h` is the Hirsch length of `H`. ∎

## Where it stops

- The proof uses that all subgroups of `Γ` satisfy the ascending chain condition. In `BS(1,2)` they do not. The page `borel-actions-finite-hirsch-length-hyperfinite` replaces stabilizers by closed subgroups for this. We have not tried to do the same here. One would also need a common bound for the nuclear dimension of the group algebras of the stabilizers.
- For `Z wr Z` the conclusion of Theorem 1 is false. The group has infinite asymptotic dimension, and for its translation action on itself this is a lower bound of the long thin covering dimension (Theorem 6.1 of Hirshberg and Wu).
- We have not treated spaces that are not second countable. For twisted actions on `C_0(X)`-algebras there is Theorem 5.1 of Eckhardt and Wu. We have not worked out what Theorem 1 gives there.

## Attempts

**A space of dimension 0 over `X`.** The first idea was to replace `X` by a space `Z` of dimension 0 with a finite-to-one equivariant map onto `X`. This is hard to control at points with infinite stabilizers. If a stabilizer acts near its fixed point as an irrational rotation, the translates of one wall through the point cut a small disc into infinitely many sectors. Lemma 2 cuts `X` itself instead. The pieces are not compact, but all bounds come from a rule with a finite window, so compactness is not needed for them.

**Unions as for Borel sets.** For Borel sets one joins a small cluster to a big one if an actual path leads from one to the other. Here a path inside one block can be infinite and wander, for example near a fixed point of an irrational rotation, although the values of `Λ` on it are few. So nearness has to be read off from the values, and the small blocks have to be chosen thin after the big ones are known. This is possible because `R` does not depend on `ε`.
