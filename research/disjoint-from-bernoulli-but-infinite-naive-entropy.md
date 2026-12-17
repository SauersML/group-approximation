---
rg: 2
id: disjoint-from-bernoulli-but-infinite-naive-entropy
kind: claim
title: Free groups have free weakly mixing actions with infinite naive entropy that are disjoint, with all their self-joinings, from every Bernoulli shift, and disjoint from all actions with completely positive Rokhlin entropy
distinct_from:
  zero-naive-entropy-is-disjoint-from-bernoulli-shifts: that shows that zero naive entropy implies disjointness from Bernoulli shifts, for every countable group; this shows that the converse fails.
  positive-naive-entropy-forces-finite-stabilizers: that is about the stabilizers of points; here the points have trivial stabilizers, and it is the characters that have infinite ones.
---
Naive entropy `h(P) = inf_F H(P^F)/|F|` is defined in `zero-naive-entropy-is-disjoint-from-bernoulli-shifts`. All actions preserve a probability measure.

**Theorem.** Let `G` be a countable group with a nonabelian free normal subgroup. There is an action of `G` by automorphisms of a compact abelian group `X` (with Haar measure) such that:
1. some partition `P` of `X` into 4 sets has `h(P) >= log 2`; so the naive entropy of the action is infinite;
2. let `Y` be any action of `G` in which every element of infinite order acts as a weakly mixing transformation, for example a Bernoulli shift, or any mixing action. In every joining of `Y` with any number of copies of `X`, however these are joined with each other, `Y` is independent of all the copies of `X` together;
3. the action on `X` is essentially free and weakly mixing.

Moreover:

4. every essentially free ergodic factor of every joining of copies of `X` has zero Rokhlin entropy.

Suppose also that `G` has no elements of finite order except 1. Then:

5. `X` is disjoint from every action of `G` in which almost every point has a nontrivial stabilizer; so every nontrivial factor of `X` is essentially free;
6. if an ergodic action `Y` of `G` is not disjoint from `X`, then `Y` has a nontrivial essentially free factor with zero Rokhlin entropy.

**The groups.** Parts 1 to 4 apply to
- all nonabelian free groups, of finite or infinite rank;
- all free products `A * B` of nontrivial countable groups, except when `A` and `B` both have order 2: the kernel of `A * B -> A × B` is free of rank `(|A|-1)(|B|-1)`;
- the fundamental groups of closed surfaces of genus at least 2, by their commutator subgroups, and `Aut(F_n)` for `n >= 2`, by the inner automorphisms;
- all countable acylindrically hyperbolic groups, so all hyperbolic groups that are not virtually cyclic, `Out(F_n)` for `n >= 3`, and most mapping class groups. By F. Dahmani, V. Guirardel and D. Osin (arXiv:1111.7048, Theorem 8.7) the normal closure of a suitable power of a loxodromic WPD element is free. It is not cyclic, since otherwise the group would be virtually cyclic.

**The printed question, with its definitions.** L. Bowen, *Zero entropy is generic* (Entropy 18 (2016) 220; the pages here are those of arXiv:1603.02621).
- Naive entropy (Definition 2, p. 22): for a partition `P` it is the infimum of `|W|^{-1}H(P^W)` over the finite `W ⊂ Γ`, and for the action it is the supremum over all partitions `P` of finite entropy. For nonamenable groups it is 0 or infinite (Theorem 7.1, p. 22).
- A joining (Definition 3, p. 23) is an invariant probability measure on the product of at most countably many actions, with the given marginals; it is a self-joining if all these actions are the same one. Two actions are disjoint (Definition 5, p. 25) "if the only joining between them is the product joining".
- Rokhlin entropy (Definition 1, p. 7) of an ergodic action is the infimum of `H(P)` over all generating partitions `P`. The definition does not ask that the action is free.
- An action has completely positive Rokhlin entropy (Definition 4, p. 25) "if every nontrivial factor has positive Rokhlin entropy".

Theorem 8.1 (p. 25) is about an ergodic essentially free action `a` and these five properties: (1) "every essentially free factor of `a` has zero Rokhlin entropy"; (2) "`a` is disjoint from all Bernoulli shifts over `Γ`"; (3) `a` is disjoint from all actions with completely positive Rokhlin entropy; (4) "every factor of every self-joining (including infinite self-joinings) of `a` has zero Rokhlin entropy"; (5) "`a` has zero naive entropy". It says that (5) implies (4), (4) implies (3), and (2) implies (1), and that (3) implies (2) if `Γ` is sofic. Remark 3 (p. 25): "However when `Γ` is nonamenable, it is an open problem whether any or all of the implications above can be reversed." In the introduction (p. 5): "It is an open problem whether all of these properties are equivalent."

**How we read (3) and (4).** Property (1) speaks of essentially free factors, property (4) of all factors. We could not reconcile (4) for factors that are not essentially free with the following example. Let `Z²` act on the full shift `S = {1,2}^Z` through a surjection `Z² -> Z`, and let `W` be an essentially free weakly mixing action of `Z²` with entropy 0. Then `W × S` is essentially free and ergodic, and it has zero naive entropy. Its factor `S` has Rokhlin entropy `log 2`, because the generating partitions of `S` are the same for `Z²` and for `Z`. The proof that (5) implies (4) (p. 26) uses Theorem 1.5 of B. Seward, *Weak containment and Rokhlin entropy* (arXiv:1602.06680, p. 3), and this theorem is stated for free actions. So we read (4) as "every essentially free factor of every self-joining has zero Rokhlin entropy". In (3) we say in the same way that an action has completely positive Rokhlin entropy if every nontrivial factor is essentially free and has positive Rokhlin entropy. This is our reading; nobody else has confirmed it.

**What this answers.** Let `G` be a nonabelian free group, or any torsion-free group in the theorem. Then `X` has the properties (1), (2), (3) and (4), but not (5):
- (2) is part 2, and (1) and (4) are part 4. If a factor of a self-joining is not ergodic, its ergodic components are factors of other self-joinings of `X`, because `X` is ergodic;
- (3) is part 6. It holds with Definition 4 as printed, too: such an action is ergodic, and it has no nontrivial factor with zero Rokhlin entropy;
- (5) fails by part 1.

So, with this reading, the five properties are not equivalent, and it is the implication from (5) to (4) that cannot be reversed. Without any reading of (3) and (4) it remains true that (2) and (1) do not imply (5). For the groups in the theorem that have torsion, `X` has (1), (2) and (4), but not (5). We do not know whether the other steps can be reversed.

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

**Lemma 3.** (a) The orbit `Hm` is infinite for every nonzero `m ∈ M`. (b) Let `g ≠ 1` be in `H_{j-1}` and `m ≠ 0` in `M_{j-1}`, and `m ≠ m_j`. Then `(g - 1)γ_jm` is not in `M_{j-1}`; in particular `gγ_jm ≠ γ_jm`. (c) `(g - 1)M` is infinite for every `g ≠ 1` in `H`.

*Proof.* (a) Let `j` be such that `m ∈ M_{j-1}` and `m_j ≠ m`; there are such `j`. If `γ_j^p m = m` in `M_j` for some `p >= 1`, then `γ_j^p m - m`, taken in `I_j`, is in `R_j`. It lives on the two vertices `H_{j-1}` and `γ_j^pH_{j-1}`. By Lemma 1 such elements of `R_j` form a space of dimension at most 1. It contains `(γ_j^p - 1)m_j ≠ 0`. So `m = m_j`, a contradiction. Hence the elements `γ_j^p m`, `p >= 0`, are all different.

(b) If `(g - 1)γ_jm = m' ∈ M_{j-1}`, then `gγ_jm - γ_jm - m'`, taken in `I_j`, is in `R_j`. It lives on the three vertices `gγ_jH_{j-1}`, `γ_jH_{j-1}` and `H_{j-1}`. They are different, because `γ_j^{-1}gγ_j ∉ H_{j-1}`. The tree that they span has the two edges `e_1` and `e_g`. So by the proof of Lemma 1 the element is `a_1(γ_j - 1)m_j + a_g g(γ_j - 1)m_j`. Its component at `γ_jH_{j-1}` is `a_1γ_jm_j`, and it is also `-γ_jm`. So `a_1m_j = -m`, and since `k` has only two elements, `m = m_j`, a contradiction.

(c) Let `g ∈ H_i`. For each `j > i` choose `v ∈ V` with `v ≠ 0` and `v ≠ m_j`. By (b) the element `(g - 1)γ_jv` is in `M_j`, but not in `M_{j-1}`. So these elements are all different. ∎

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

*Essentially free.* Let `g ≠ 1`. The set of all `x` with `gx = x` is the group of all `x` that are 1 on `(g - 1)N`. It has measure 0 if `(g - 1)N` is infinite. For `g ∈ H` this is Lemma 3(c). For `g ∉ H` and `m ∈ M` the element `(g - 1)m` has the component `-m` in the block `M`, since `gM ≠ M`. So these elements are all different, and `M` is infinite. ∎

## 5. Actions with nontrivial stabilizers

*Proof of part 5.* We show a little more: `G` may have elements of finite order, but almost every stabilizer in the action `Z` contains an element of infinite order. Let `J` be a joining of `X` and `Z`. For `z ∈ N` let `ψ_z` be the conditional expectation of the function `x(z)` given `Z`. Since `J` is invariant, `ψ_{gz}(w) = ψ_z(g^{-1}w)` for `g ∈ G` and almost all `w ∈ Z`. We have to show that `ψ_z = 0` for `z ≠ 0`. For `g ∈ G` let `Z_g` be the set of all `w ∈ Z` with `gw = w`.

*(i) If `g^qz ≠ z` for all `q >= 1`, then `ψ_z = 0` almost everywhere on `Z_g`.* On `Z_g` we have `ψ_z = ψ_{g^qz}` for all `q`. So there `ψ_z` is the conditional expectation of `p^{-1} Σ_{q<p} x(g^qz)`. The characters in this sum are different, so they are orthonormal in `L²(X)`, and the norm of this average is `p^{-1/2}`. Let `p -> ∞`.

*(ii)* Suppose that `ψ_z ≠ 0` on a set of positive measure. Then there are a `g` of infinite order and a set `B ⊂ Z_g` of positive measure on which `ψ_z` has no zeros. By (i), `g^qz = z` for some `q >= 1`. Let `am` be a nonzero component of `z`, `a ∈ G`, `0 ≠ m ∈ M`. The element `g^q` permutes the finitely many blocks in which `z` has a nonzero component. So a power `g^r`, `r >= 1`, maps the block `aM` to itself, and this means `g^r ∈ aHa^{-1} = H`. Since `Z_g ⊂ Z_{g^r}`, we may replace `g` by `g^r`. So `1 ≠ g ∈ H`. Put `h = a^{-1}ga`; this is also in `H`, and `h ≠ 1`.

Every nonzero element of the infinite set `M` is an `m_j`. So we can choose `j_1 < j_2 < ...` such that `h ∈ H_{j_1 - 1}`, `m ∈ M_{j_1 - 1}`, and `m_{j_s}` is different from `γ_{j_r}^{-1}m` for all `r < s`. Put `c_r = aγ_{j_r}^{-1}a^{-1} ∈ H`. The sets `c_rB` have the same positive measure. So two of them, for `r < s`, meet in a set of positive measure. With `c = c_r^{-1}c_s` the set `B ∩ cB` has positive measure. It is a subset of `cZ_g = Z_{cgc^{-1}}`, and `ψ_z` has no zeros on it. By (i), `cg^qc^{-1}z = z` for some `q >= 1`, that is, `g^qc^{-1}z = c^{-1}z`. Now compare the components in the block `aM`. The one of `c^{-1}z` is `c^{-1}am = aγ_{j_s}γ_{j_r}^{-1}m`, and `g^qa = ah^q`. So

    h^q γ_{j_s} m' = γ_{j_s} m'      with m' = γ_{j_r}^{-1}m.

But `h^q ≠ 1`, since `H` is free, and `m'` is a nonzero element of `M_{j_s - 1}` with `m' ≠ m_{j_s}`. This contradicts Lemma 3(b).

In a nontrivial factor of `X` the set of points with nontrivial stabilizer has measure 0 or 1, since the factor is ergodic. It is not 1, since a nontrivial factor is not disjoint from `X`. ∎

## 6. Rokhlin entropy

We use the factor theorem of B. Seward (arXiv:1804.05269): an essentially free ergodic action with positive Rokhlin entropy has a Bernoulli shift with more than one point as a factor.

*Proof of part 4.* If a factor of a joining of copies of `X` had positive Rokhlin entropy, and were essentially free and ergodic, then a nontrivial Bernoulli shift would be a factor of this joining. By part 2 it would be independent of all the copies of `X`, and so of itself, a contradiction. ∎

*Proof of part 6.* Let `G` be torsion-free, let `J` be a joining of `X` and the ergodic action `Y` that is not the product, and let `ψ_z` be the conditional expectation of `x(z)` given `Y`. Then `ψ_z` is not 0 for some `z ≠ 0`. It has integral 0, so it is not constant. The functions `ψ_z`, `z ∈ N`, generate a factor `Z` of `Y`, which is not trivial, and the joining of `X` and `Z` is not the product. Since `Z` is ergodic, almost all stabilizers are trivial, or almost none. The second is excluded by part 5. So `Z` is essentially free.

`Z` is a factor of an infinite self-joining of `X`. For this take infinitely many copies of `X`, joined with `Y` by `J` and relatively independent over `Y`. By the law of large numbers the averages of `x_1(z), ..., x_n(z)` converge almost everywhere to `ψ_z`. So `Z` has zero Rokhlin entropy by part 4. ∎

**Remark.** In part 4 the words "essentially free" cannot be left out. Let `H` act trivially on `V`. There is a homomorphism `φ: M -> V` of `kH`-modules which is the identity on `V ⊂ M`: if it is given on `M_{i-1}`, put `φ(cm) = φ(m)` on `I_i`; this is 0 on `R_i`. It induces a surjective homomorphism of `kG`-modules

    N = kG ⊗_{kH} M -> kG ⊗_{kH} V = ⊕_{q ∈ Q} qV,      Q = G/H.

The dual group of the right side is a closed `G`-invariant subgroup `S` of `X`. With its Haar measure it is the full shift with 4 symbols over the infinite group `Q`, on which `G` acts through `Q`. Let `x ∈ X` and `t ∈ S` be independent, both distributed by the Haar measures. Then the distribution of `(x, xt)` is a joining of `X` with itself, and `t` is a factor of it. If `G` is free and `E = G`, then `Q` is free abelian, and the Rokhlin entropy of this factor is `log 4`. Its naive entropy as an action of `G` is 0, since `H` is infinite and acts trivially.

# A remark on spectra

Let `G = H` be free of infinite rank, and `N = M`. Then by (*) the representation of `G` on the functions in `L²(X)` with integral 0 is a direct sum of representations `ℓ²(G/Λ)` with infinite groups `Λ`. An intertwining operator from `ℓ²(G/Λ)` to `ℓ²(G)` sends the basis vector of the coset `Λ` to a vector fixed by `Λ`, and this is 0. So this representation has no nonzero subrepresentation in common with multiples of the regular representation, although the naive entropy is infinite. For other `G` our action need not have this property: a sum of elements in different blocks can have a finite stabilizer.

# State of checking

Written on 2026-12-16. No second reader has checked it, and there is no Lean version. The proof is complete on this page, except for two cited facts: naive entropy is 0 or infinite (Bowen), used only for the word "infinite" in part 1; and Seward's factor theorem, used in parts 4 and 6. An earlier version of this page of the same day said that (3) does not imply (4). That used a factor that is not essentially free; see "How we read (3) and (4)". The list of groups also uses the cited theorem of Dahmani, Guirardel and Osin.

**Search** (2026-12-16): this repository; the titles in the list of OpenAI's preprints (entropy, Rokhlin, naive, disjoint); the sources of Bowen's papers arXiv:1603.02621 and arXiv:1704.06349 and of P. Burton, *Naive entropy of dynamical systems* (arXiv:1503.06360); web searches. We found no earlier answer. This is not a priority claim.
