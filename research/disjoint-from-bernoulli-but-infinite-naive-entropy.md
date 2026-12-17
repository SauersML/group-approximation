---
rg: 2
id: disjoint-from-bernoulli-but-infinite-naive-entropy
kind: claim
title: Every countable group with a nonabelian free normal subgroup has a free weakly mixing action with infinite naive entropy that is disjoint, with all its self-joinings, from every Bernoulli shift
distinct_from:
  zero-naive-entropy-is-disjoint-from-bernoulli-shifts: that shows that zero naive entropy implies disjointness from Bernoulli shifts, for every countable group; this shows that the converse fails.
  positive-naive-entropy-forces-finite-stabilizers: that is about the stabilizers of points; here the points have trivial stabilizers, and it is the characters that have infinite ones.
---
Naive entropy `h(P) = inf_F H(P^F)/|F|` is defined in `zero-naive-entropy-is-disjoint-from-bernoulli-shifts`. All actions preserve a probability measure.

**Theorem.** Let `G` be a countable group with a nonabelian free normal subgroup. There is an action of `G` by automorphisms of a compact abelian group `X` (with Haar measure) such that:
1. some partition `P` of `X` into 4 sets has `h(P) >= log 2`; so the naive entropy of the action is infinite;
2. let `Y` be any action of `G` in which every element of infinite order acts as a weakly mixing transformation, for example a Bernoulli shift, or any mixing action. In every joining of `Y` with any number of copies of `X`, however these are joined with each other, `Y` is independent of all the copies of `X` together;
3. the action on `X` is essentially free and weakly mixing.

**The groups.** The theorem applies to
- all nonabelian free groups, of finite or infinite rank;
- all free products `A * B` of nontrivial countable groups, except when `A` and `B` both have order 2: the kernel of `A * B -> A × B` is free of rank `(|A|-1)(|B|-1)`;
- the fundamental groups of closed surfaces of genus at least 2, by their commutator subgroups, and `Aut(F_n)` for `n >= 2`, by the inner automorphisms;
- all countable acylindrically hyperbolic groups, so all hyperbolic groups that are not virtually cyclic, `Out(F_n)` for `n >= 3`, and most mapping class groups. By F. Dahmani, V. Guirardel and D. Osin (arXiv:1111.7048, Theorem 8.7) the normal closure of a suitable power of a loxodromic WPD element is free. It is not cyclic, since otherwise the group would be virtually cyclic.

**The printed question.** L. Bowen, *Zero entropy is generic* (arXiv:1603.02621, Entropy 18 (2016) 220), in the section "Five strengthenings of zero entropy": "when `Γ` is nonamenable, it is an open problem whether any or all of the implications above can be reversed." The introduction asks whether all five properties are equivalent. They are, for an ergodic essentially free action: (1) all essentially free factors have zero Rokhlin entropy, (2) it is disjoint from all Bernoulli shifts, (3) it is disjoint from all actions with completely positive Rokhlin entropy, (4) all factors of all self-joinings have zero Rokhlin entropy, (5) it has zero naive entropy. For sofic groups (5) implies (4), (4) implies (3), (3) implies (2), and (2) implies (1). For amenable groups all are equivalent.

**What this answers.** For every group in the theorem, (2) does not imply (5). So the five properties are not equivalent for these groups, and if the group is sofic, at least one of the three steps from (5) to (2) cannot be reversed. We do not say which one. By B. Seward's factor theorem (arXiv:1804.05269) an essentially free ergodic action with positive Rokhlin entropy has a Bernoulli shift as a factor. So by part 2 all essentially free ergodic factors of all self-joinings of our `X` have zero Rokhlin entropy. This is (4), except for the other factors, about which we say nothing.

**What it means.** For an amenable group positive entropy always shows itself in a Bernoulli factor. Here entropy is as large as possible in the naive sense, uniformly over all finite sets, and no trace of independence can be found, not even after joining the action with itself. So "no relation to Bernoulli shifts" and "zero naive entropy" are two different ideas of determinism. The first is weaker, by `zero-naive-entropy-is-disjoint-from-bernoulli-shifts`.

**The idea.** A character of `X` with an infinite stabilizer cannot correlate with a Bernoulli shift. So we want a module in which every element has an infinite stabilizer, but in which finitely many elements still have many independent translates. Over `Z` this is impossible. Over a free group of infinite rank one can give each element a stabilizer of its own, by a new free generator. Each such step costs at most one dimension for each edge of a tree, and a finite tree has one edge less than it has vertices. So the bound "dimension at least `|F| + 1`" survives infinitely many steps. Inducing the module from a normal subgroup to `G` keeps what is needed.

**What we do not know.** Whether every group that is not amenable has such an action. Our proof says nothing about `SL_3(Z)`, whose normal subgroups are finite or of finite index, or about nonamenable groups without free subgroups.

# Proof

Let `E` be a nonabelian free normal subgroup of `G`, and `H = [E, E]`. Then `H` is free of infinite rank, and it is normal in `G`, because it is a characteristic subgroup of `E`. Let `γ_1, γ_2, ...` be a free basis of `H`, and let `H_i` be the subgroup generated by `γ_1, ..., γ_i`; so `H_0 = 1`.

## 1. The module over H

Let `k` be the field with two elements, and `M_0 = V = k²`. We define `kH_i`-modules `M_i` step by step. Let `i >= 1`, and let `m_i` be a nonzero element of `M_{i-1}`, to be chosen later. Put

    I_i = kH_i ⊗_{kH_{i-1}} M_{i-1} = ⊕_c cM_{i-1}      (c ∈ H_i/H_{i-1}),
    R_i = the k-span of all g(γ_i - 1)m_i, g ∈ H_i,        M_i = I_i/R_i.

Let `𝒯_i` be the graph with vertex set `H_i/H_{i-1}` and one edge `e_g` for each `g ∈ H_i`, from `gH_{i-1}` to `gγ_iH_{i-1}`. Since `H_i = H_{i-1} * <γ_i>`, this is a tree: the Bass-Serre tree of `H_i` as an HNN extension of `H_{i-1}` with trivial edge groups and stable letter `γ_i`.

**Lemma 1.** Let `C` be a set of `t >= 1` vertices of `𝒯_i`, `t` finite. Then `dim_k(R_i ∩ ⊕_{c ∈ C} cM_{i-1}) <= t - 1`.

*Proof.* For a function `a: H_i -> k` with finite support put `r(a) = Σ_g a_g g(γ_i - 1)m_i`. The component of `r(a)` at the vertex `c` is

    Σ_{g: gγ_i ∈ c} a_g gγ_i m_i - Σ_{g ∈ c} a_g g m_i.

There is one term for each edge at `c`: the coefficient of the edge times a nonzero vector of `cM_{i-1}`. Let `𝒜` be the space of all `a` with `r(a) ∈ ⊕_{c ∈ C} cM_{i-1}`. We show `dim 𝒜 <= t - 1`. Let `T` be the finite subtree spanned by `C`; all its leaves are in `C`.

*`a ∈ 𝒜` is 0 outside `T`.* Otherwise consider the edges outside `T` with `a_g ≠ 0`, and among their end points a vertex `c` with the largest distance to `T`. Then `c` is not in `T`, and it is on exactly one edge with a nonzero coefficient, since every other edge at `c` leads farther away. So the component of `r(a)` at `c` is not 0. But `c ∉ C`.

*The rest.* Choose a root `c_0 ∈ C` of `T`. Each vertex `c ≠ c_0` of `T` has a parent edge. If `c ∉ C`, the component at `c` is 0. Apply to it a linear functional that is 1 on the vector of the parent edge. This expresses the coefficient of the parent edge by the coefficients of the child edges. So `a` is determined by the coefficients of the parent edges of the `t - 1` vertices in `C \ {c_0}`. ∎

For `t = 1` the lemma says that `M_{i-1} -> M_i` is injective. So we regard `M_{i-1}` as a subset of `M_i`. This is compatible with the action of `H_{i-1}`, and the union `M` of all `M_i` is a `kH`-module.

**Lemma 2.** For every `i` and every finite nonempty `F ⊂ H_i` the span of `FV` in `M_i` has dimension at least `|F| + 1`.

*Proof.* For `i = 0` the dimension is 2 and `|F| = 1`. Let `i >= 1`. Let `C` be the set of cosets `c ∈ H_i/H_{i-1}` that meet `F`, `t = |C|`, and `F ∩ c = g_c F_c` with `g_c ∈ c` and `F_c ⊂ H_{i-1}`. In `I_i` the span of `FV` is the direct sum of the spaces `g_c · span(F_c V)`. By induction its dimension is at least `Σ_c (|F_c| + 1) = |F| + t`. By Lemma 1 at most `t - 1` dimensions are lost in `M_i`. ∎

*Choice of the `m_i`.* All `M_i` are countable. So we can choose the `m_i ∈ M_{i-1}` such that every nonzero element of `M` is equal to `m_i` for some `i`. Since `(γ_i - 1)m_i = 0` in `M_i`:

**Every nonzero `m ∈ M` is fixed by one of the `γ_i`.**      (*)

**Lemma 3.** (a) The orbit `Hm` is infinite for every nonzero `m ∈ M`. (b) `(g - 1)M` is infinite for every `g ≠ 1` in `H`.

*Proof.* (a) Let `j` be such that `m ∈ M_{j-1}` and `m_j ≠ m`; there are such `j`. If `γ_j^p m = m` in `M_j` for some `p >= 1`, then `γ_j^p m - m`, taken in `I_j`, is in `R_j`. It lives on the two vertices `H_{j-1}` and `γ_j^pH_{j-1}`. By Lemma 1 such elements of `R_j` form a space of dimension at most 1. It contains `(γ_j^p - 1)m_j ≠ 0`. So `m = m_j`, a contradiction. Hence the elements `γ_j^p m`, `p >= 0`, are all different.

(b) Let `g ∈ H_i` and `j > i`. Choose `v ∈ V` with `v ≠ 0` and `v ≠ m_j`, and put `w_j = (g - 1)γ_j v ∈ M_j`. We show that `w_j ∉ M_{j-1}`; then the `w_j` are all different. If `w_j = m ∈ M_{j-1}`, then `gγ_jv - γ_jv - m`, taken in `I_j`, is in `R_j`. It lives on the three vertices `gγ_jH_{j-1}`, `γ_jH_{j-1}` and `H_{j-1}`. They are different, because `γ_j^{-1}gγ_j ∉ H_{j-1}`. The tree that they span has the two edges `e_1` and `e_g`. So by the proof of Lemma 1 the element is `a_1(γ_j - 1)m_j + a_g g(γ_j - 1)m_j`. Its component at `γ_jH_{j-1}` is `a_1γ_jm_j`, and it is also `-γ_jv`. So `a_1m_j = -v`, and since `k` has only two elements, `v = m_j`, a contradiction. ∎

## 2. The module over G, the action, and its naive entropy

Let `N = kG ⊗_{kH} M = ⊕_c cM`, `c ∈ G/H`, and `V ⊂ M = 1·M ⊂ N`. For a finite nonempty `F ⊂ G` write `F ∩ c = g_c F_c` with `F_c ⊂ H`, for the `t` cosets `c` that meet `F`. The span of `FV` in `N` is the direct sum of the `g_c · span(F_c V)`. By Lemma 2

    dim_k span(FV) >= |F| + t >= |F| + 1.      (**)

Let `X` be the compact group of all homomorphisms `x: N -> {1, -1}`, with Haar measure `μ`, and `(gx)(z) = x(g^{-1}z)`. Let `P` be the partition of `X` by the restriction of `x` to `V`; it has 4 sets of equal measure. For `f ∈ G` the partition `f^{-1}P` is the partition by the restriction of `x` to `f^{-1}V`. So `P^F` is the partition by the restriction of `x` to the span `U` of `F^{-1}V`. This restriction is uniformly distributed on the dual group of `U`. By (**)

    H(P^F) = dim_k(U) log 2 >= (|F| + 1) log 2      for every finite nonempty F ⊂ G.

So `h(P) >= log 2`. For a group that is not amenable the naive entropy of an action is 0 or infinite (Bowen; the argument is `h(P^W) >= h(P) inf_F |WF|/|F|`, and the infimum is unbounded in `W`). This is part 1.

## 3. Independence

*Proof of part 2.* It is enough to treat finitely many copies. Let `J` be a joining of `n` copies of `X` with `Y`. For `z = (z_1, ..., z_n) ∈ N^n` let `χ_z(x) = x_1(z_1)...x_n(z_n)`. These functions span a dense subspace of `L²(X^n, J)`. So we have to show

    ∫ χ_z(x) f(y) dJ = 0      for all z ∈ N^n and all bounded f on Y with integral 0.

The module `N^n` is the direct sum of the spaces `cM` in its `n` copies of `N`; call them the blocks. Since `H` is normal in `G`, every element `γ` of `H` maps each block to itself: `γcM = c(c^{-1}γc)M = cM`. We use induction on the number `s` of blocks in which `z` has a nonzero component. For `s = 0` there is nothing to show.

Let `s >= 1`, and let `cm`, `0 ≠ m ∈ M`, be the component of `z` in one block. By (*) some `γ_i` fixes `m`. So `γ = cγ_ic^{-1}` fixes `cm`, it is in `H`, and it has infinite order. For every integer `p` the element `γ^pz - z` is 0 in this block, and in all blocks where `z` is 0. So it has at most `s - 1` nonzero components.

Let `U` be the unitary operator of `γ` on `L²(J)` and on `L²(Y)`, and `u = χ_z f`. The values of `χ_z` are `±1`, so

    <U^p u, u> = ∫ χ_{γ^pz - z}(x) · (U^p f · f̄)(y) dJ.

By induction, applied to the function `U^p f · f̄` minus its integral, this is the product of the integrals of the two factors. So `|<U^p u, u>| <= |<U^p f, f>|`. Since `γ` acts on `Y` as a weakly mixing transformation, the averages of `|<U^p f, f>|` over `0 <= p < q` tend to 0 for `q -> ∞`. Hence

    ‖q^{-1} Σ_{p<q} U^p u‖² <= q^{-2} Σ_{p,p'<q} |<U^{p-p'} f, f>| -> 0.

All `U^p u` have the same integral. So `∫u dJ = 0`. ∎

## 4. Weakly mixing and free

*Weakly mixing.* `G` permutes the orthonormal basis of `L²(X)` that consists of the characters `x -> x(z)`, `z ∈ N`. So it is enough that `Gz` is infinite for every `z ≠ 0`. Let `cm ≠ 0` be a component of `z`. `H` maps the blocks to themselves, and the orbit of `cm` under `H = cHc^{-1}` is `cHm`, which is infinite by Lemma 3(a). So `Hz` is infinite.

*Essentially free.* Let `g ≠ 1`. The set of all `x` with `gx = x` is the group of all `x` that are 1 on `(g - 1)N`. It has measure 0 if `(g - 1)N` is infinite. For `g ∈ H` this is Lemma 3(b). For `g ∉ H` and `m ∈ M` the element `(g - 1)m` has the component `-m` in the block `M`, since `gM ≠ M`. So these elements are all different, and `M` is infinite. ∎

# A remark on spectra

Let `G = H` be free of infinite rank, and `N = M`. Then by (*) the representation of `G` on the functions in `L²(X)` with integral 0 is a direct sum of representations `ℓ²(G/Λ)` with infinite groups `Λ`. An intertwining operator from `ℓ²(G/Λ)` to `ℓ²(G)` sends the basis vector of the coset `Λ` to a vector fixed by `Λ`, and this is 0. So this representation has no nonzero subrepresentation in common with multiples of the regular representation, although the naive entropy is infinite. For other `G` our action need not have this property: a sum of elements in different blocks can have a finite stabilizer.

# State of checking

Written on 2026-12-16. No second reader has checked it, and there is no Lean version. The proof is complete on this page, except for Bowen's remark that naive entropy is 0 or infinite, which is only used for the word "infinite" in part 1. The list of groups and the paragraph "What this answers" also use the cited theorems.

**Search** (2026-12-16): this repository; the titles in the list of OpenAI's preprints (entropy, Rokhlin, naive, disjoint); the sources of Bowen's papers arXiv:1603.02621 and arXiv:1704.06349 and of P. Burton, *Naive entropy of dynamical systems* (arXiv:1503.06360); web searches. We found no earlier answer. This is not a priority claim.
