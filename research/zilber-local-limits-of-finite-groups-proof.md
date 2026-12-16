---
rg: 2
id: zilber-local-limits-of-finite-groups-proof
kind: route
title: "The pieces of a separable local ultraproduct are compact, so Baire's theorem gives local compactness; conversely, words in a free group carry the metric of G to finite quotients of the free group"
target: zilber-local-limits-of-finite-groups
requires: []
---
## 0. The definition

This is Section 2.8 and 2.9 of arXiv:2604.00720v2 for groups, with the multiplication as a function. Then the language has no predicates besides the distances and the sorts, and condition (11) of the paper is empty. The other reading is in Section 4.

Let `G_i`, `i ∈ I`, be groups, with subsets `S_1(G_i) ⊆ S_2(G_i) ⊆ ...` whose union is `G_i`, and with functions `d_i: G_i × G_i -> [0, ∞)` such that `d_i ≤ m` on `S_m(G_i) × S_m(G_i)`. Let `D` be a nonprincipal ultrafilter on `I`, and `*G = Π G_i/D`. For `m ∈ N` let `*S_m ⊆ *G` be the ultraproduct of the sets `S_m(G_i)`, and let `*G^loc` be the union of the `*S_m` over all `m ∈ N`. For `x = [x_i]` and `y = [y_i]` in `*S_m` let `d(x, y) = lim_D d_i(x_i, y_i)`. It is required that

- `*G^loc` is a subgroup of `*G`,
- `d` is a pseudometric on `*G^loc`, and
- the relation `x ≈ y`, defined by `d(x, y) = 0`, is compatible with the multiplication.

Then `G^loc = *G^loc/≈` is a group with a metric `d`. It is called the *local ultraproduct*. There is no completion in the definition; see Section 5. (Zilber writes `d_m = d/m` on `S_m`, with values in `[0, 1]`.) If the `G_i` are finite, we may assume that `D` is countably incomplete, that is, that there are `J_1 ⊇ J_2 ⊇ ...` in `D` with empty intersection. Otherwise the function `i ↦ |G_i|` is constant on a set in `D`, so `*G` is finite, and a finite group is locally compact.

Let `S_m^loc` be the image of `*S_m` in `G^loc`. So `G^loc = ∪_m S_m^loc`.

## 1. Separable limits are locally compact

*This part does not use that the `G_i` are finite, only that `D` is countably incomplete. The lemma does not use the multiplication at all.*

**Lemma.** *If `G^loc` is separable, then every `S_m^loc` is compact.*

*Proof.* *Totally bounded.* Suppose not. Then there are `ε > 0` and `a_1, a_2, ... ∈ *S_m` with `d(a_k, a_l) > ε` for `k ≠ l`. Write `a_k = [a_k(i)]` with `a_k(i) ∈ S_m(G_i)`. The set of all `i` with `d_i(a_k(i), a_l(i)) > ε` for all `k ≠ l` with `k, l ≤ n` lies in `D`. So there are `J_1 ⊇ J_2 ⊇ ...` in `D` with empty intersection such that this holds for all `i ∈ J_n`. For `i ∈ J_1` let `n(i)` be the largest `n` with `i ∈ J_n`. For every `n`, `n(i) ≥ n` for all `i ∈ J_n`. For a sequence `s ∈ {0, 1}^N` let `f_s(i) ≤ n(i)` be the number that codes the first `⌊log_2 n(i)⌋` terms of `s`, and let `b_s = [a_{f_s(i)}(i)] ∈ *S_m`. If `s ≠ s'`, then `f_s(i) ≠ f_{s'}(i)` as soon as `n(i)` is large, hence for all `i` in a set of `D`. So `d(b_s, b_{s'}) ≥ ε`. This is an uncountable set of points with mutual distances at least `ε`, and `G^loc` is not separable.

*Complete.* Let `b_1, b_2, ... ∈ *S_m` with `d(b_k, b_l) < 2^{-k}` for `k < l`. As before there are `J_1 ⊇ J_2 ⊇ ...` in `D` with empty intersection such that `d_i(b_k(i), b_l(i)) < 2^{-k}` for all `i ∈ J_n` and `k < l ≤ n`. Let `b = [b_{n(i)}(i)] ∈ *S_m`. For `i ∈ J_{k+1}` we have `k < n(i)`, so `d(b_k, b) ≤ 2^{-k}` for all `k`. So every Cauchy sequence in `S_m^loc` has a convergent subsequence. ∎

Now let `G` be a Polish group with a group isomorphism onto `G^loc` that is a homeomorphism. By the lemma `G` is a countable union of compact sets. These are closed in `G`, and `G` is a Baire space. So one of them has an inner point, and this point has a compact neighbourhood. By translation `G` is locally compact. This proves part 1. ∎

**The two groups of the question.** `Diff⁺(S¹)` with the `C^∞` topology is a Polish group. Near the identity it is homeomorphic to a neighbourhood of 0 in the Fréchet space `C^∞(S¹)` of the periodic functions, by `h ↦ h~ - id`, where `h~` is the lift of `h` to the line that is close to the identity. A Hausdorff topological vector space of infinite dimension is not locally compact. The Virasoro group is, as a space, the product of `ℝ` with `Diff⁺(S¹)` or with its universal cover, with a multiplication given by a continuous cocycle. So it is a Polish group too, and it is not locally compact. For `C^k` diffeomorphisms use `C^k(S¹)` instead.

## 2. Locally compact groups are local limits

Let `G` be a locally compact group with a countable base. By a theorem of Struble its topology comes from a left-invariant metric `d` for which all closed balls are compact; let `d` be any such metric. Write `|g| = d(1, g)`. Then `|g^{-1}| = |g|` and `|gh| ≤ |g| + |h|`.

Let `F` be the free group on `x_1, x_2, ...`, and let `π: F -> G` be a homomorphism with dense image; it exists since `G` has a countable dense subset. For `i ≥ 1` choose a finite set `V_i ⊆ F` with `1 ∈ V_i = V_i^{-1}` such that every `g ∈ G` with `|g| < i` has distance at most `1/i` from some element of `π(V_i)`. This is possible, since the ball is relatively compact and `π(F)` is dense. Let `V_i^k` be the set of all products of `k` elements of `V_i`. As free groups are residually finite, there are a finite group `G_i` and a homomorphism `q_i: F -> G_i` onto `G_i` that is injective on the finite set `V_i^{2^i}`.

For `1 ≤ m < i` let

    S_m(G_i) = q_i({w ∈ V_i^{2^m} : |π(w)| < m/2}),

and let `S_m(G_i) = G_i` for `m ≥ i`. As `1 ∈ V_i`, this is an increasing sequence. For `i ≥ 2` and `x = q_i(w)` and `y = q_i(v)` in `S_{i-1}(G_i)`, with `w, v ∈ V_i^{2^{i-1}}`, let `d_i(x, y) = d(π(w), π(v))`. This is well defined, since `q_i` is injective there. If `x` and `y` are in `S_m(G_i)`, `m < i`, then `d_i(x, y) < m`. For all other pairs, and for all pairs if `i = 1`, let `d_i(x, y) = 1`. So `d_i ≤ m` on `S_m(G_i)` for all `m ≥ 1`.

Let `D` be a nonprincipal ultrafilter on the set of positive integers. An element of `*S_m` has the form `x = [q_i(w_i)]` with `w_i ∈ V_i^{2^m}` and `|π(w_i)| < m/2`, for almost all `i`. The words `w_i` are determined by `x` for almost all `i`. Put `L(x) = lim_D π(w_i) ∈ G`. The limit exists, since closed balls are compact. We check the conditions.

- *Subgroup.* Let `x = [q_i(w_i)]` and `y = [q_i(v_i)]` be in `*S_m`. Then `w_i v_i ∈ V_i^{2^{m+1}}` and `|π(w_i v_i)| < m`. So `xy ∈ *S_{2m}`, as `2m ≥ m + 1`. Also `x^{-1} ∈ *S_m`, since `V_i = V_i^{-1}`.
- *`L` is a homomorphism,* since `xy = [q_i(w_i v_i)]` and `π` is a homomorphism, and multiplication in `G` is continuous.
- *Distance.* `d(x, y) = lim_D d(π(w_i), π(v_i)) = d(L(x), L(y))`. So `d` is a pseudometric, `x ≈ y` holds if and only if `L(x) = L(y)`, and this is compatible with the multiplication.
- *`L` is onto.* Let `g ∈ G` and `m ≥ 1` with `|g| < m/2`. For `i > |g|` there is a `w_i ∈ V_i` with `d(π(w_i), g) ≤ 1/i`, and `|π(w_i)| < m/2` for large `i`. So `x = [q_i(w_i)] ∈ *S_m` and `L(x) = g`.

Hence `L` induces an isometric isomorphism from `G^loc` onto `G`. ∎

## 3. The two groups, without a topology

*This part again uses only that `D` is countably incomplete, not that the `G_i` are finite.*

Let `G = Diff⁺(S¹)`. Let `E` be `G` or the Virasoro group, and `p: E -> G` the identity or the projection. Suppose that there is an isomorphism of abstract groups from `G^loc` onto `E`, and let `Λ: *G^loc -> E` be the composition with the quotient map. So `Λ` is onto, and `Λ(x) = 1` if and only if `d(x, 1) = 0`. Let `A_m = p(Λ(*S_m)) ⊆ G`. Then `G = ∪_m A_m`.

*A countable test for the kernel of `p`.* Let `E_0` be a countable dense subset of `E` in its usual topology. For `c ∈ E`,

    p(c) = 1  if and only if  [[c, k], k'] = 1 for all k, k' ∈ E_0.

Indeed, `p` is a composition of at most two central extensions, so `p(c) = 1` implies `[[c, k], k'] = 1` for all `k, k' ∈ E`. Conversely, if this holds for `k, k' ∈ E_0`, then by continuity it holds for all `k, k' ∈ E`. As `G` has trivial centre, it follows that `[p(c), g] = 1` for all `g ∈ G`, and then that `p(c) = 1`.

*A countable test for `gU ∩ V = ∅`.* For an open interval `U ⊆ S¹` let `G_U` be the group of all `f ∈ G` that are the identity outside `U`. Choose a countable set `E_U ⊆ p^{-1}(G_U)` such that `p(E_U)` is dense in `G_U`. For `y ∈ E`, `g = p(y)`, and open intervals `U`, `V`,

    gU ∩ V = ∅  if and only if  p([y f y^{-1}, h]) = 1 for all f ∈ E_U, h ∈ E_V.

If `gU ∩ V = ∅`, then `g G_U g^{-1} = G_{gU}` commutes with `G_V`. If `gU ∩ V` is not empty, it contains an open interval `W`. Then `G_{gU}` and `G_V` both contain the group `G_W`, which is not abelian, so they do not commute, and by continuity the elements of `p(E_U)` and `p(E_V)` suffice to see this.

*`A_m` is closed in `Homeo⁺(S¹)` with the topology of uniform convergence.* By the two tests, for given `U` and `V` the set of all `x ∈ *S_m` with `p(Λ(x))U ∩ V = ∅` is given by countably many conditions `d(w(x), 1) = 0`, where `w(x)` is a word in `x` and in fixed elements of `*G^loc`. Each of them is the conjunction over `n ≥ 1` of the conditions that `x` lies in the ultraproduct of the sets `{a ∈ S_m(G_i) : d_i(w_i(a), 1) < 1/n}`, where `w_i` is the same word with representatives of the fixed elements in `G_i`. So this set is an intersection of countably many ultraproducts of subsets of the `S_m(G_i)`. Now let `h ∈ Homeo⁺(S¹)` be a uniform limit of elements of `A_m`. Let `P` be the set of all pairs `(U, V)` of open intervals with rational end points such that `h` maps the closure of `U` to a set disjoint from the closure of `V`. For finitely many pairs in `P` there is a `g ∈ A_m`, close to `h`, with `gU ∩ V = ∅` for these pairs. As `D` is countably incomplete, countably many ultraproducts of sets have a common point if any finitely many of them have one. So there is one `x ∈ *S_m` such that `g = p(Λ(x))` satisfies `gU ∩ V = ∅` for all `(U, V) ∈ P`. If `g(t) ≠ h(t)` for some `t`, there is a pair `(U, V) ∈ P` with `t ∈ U` and `g(t) ∈ V`, a contradiction. So `h = g ∈ A_m`.

*End of the proof.* The sets `A_m` are also closed in `G` with the `C^∞` topology, which is finer. By Baire's theorem some `A_m` contains all `g ∈ G` with `‖g - f‖_{C^k} < ε`, for some `f ∈ G`, `k ≥ 1` and `ε > 0`. Take a periodic function `φ` that is `C^k` but not `C^∞`, with a small `C^k` norm, and smooth functions `φ_n` that converge to `φ` in `C^k`. Then `f + φ_n ∈ A_m` for large `n`, and these converge uniformly to the homeomorphism `f + φ`. So `f + φ ∈ A_m ⊆ G`, but `f + φ` is not smooth. This contradiction proves part 3 for `Diff⁺(S¹)` and for the Virasoro group. If `D` is not countably incomplete and the `G_i` are finite, then `G^loc` is finite, and there is nothing to prove.

For `C^k` diffeomorphisms take `E = G`, and at the end a function `φ` whose derivative of order `k - 1` is Lipschitz with a small constant but which is not `C^k`. It is a uniform limit of smooth functions with small `C^k` norm. ∎

## 4. The literal reading of condition (11)

Condition (11) of the paper reads: for each predicate `P` of the language and each point `(a_1, ..., a_n)` of the local part where `P` is false, there is a `δ > 0` such that `P` is false at all `(x_1, ..., x_n)` with `d(a_k, x_k) < δ`. Suppose that the graph of the multiplication, `P(x, y, z) :⟺ xy = z`, is one of the predicates. Then by (11) the truth of `P` does not change if one replaces the entries by others at distance 0. If `G^loc` is a group with the multiplication given by `P`, and `e` represents its unit, then `P(e, e, e)` holds, so `e = 1` in `*G`. Let `x ≈ z`. Then `P(x, 1, x)` holds, and `(x, 1, x)` has distance 0 from `(x, 1, z)`. So `P(x, 1, z)` cannot be false, and `x = z`. Hence `G^loc = *G^loc` is a subset of `*G`, and since `P` has the same meaning on both, a group `G` with `G ≅ G^loc` is isomorphic to a subgroup of the ultraproduct `*G` of finite groups.

(In the examples of the paper with the field `ℝ` there are different elements with distance 0. In the notation of its Sections 3.2 and 3.3, take `z = (l + 1) · l^{-1}`, with the infinite number `l`. Then `z ≠ 1`, but `d(z, 1)` is the standard part of `1/l`, which is 0. So `z · 1 = 1` is false at distance 0 from the true equation `z · 1 = z`, and (11) fails for the graph of the multiplication. So this cannot be what is meant there.)

*Every finitely presented subgroup `K` of an ultraproduct of finite groups is residually finite.* For `1 ≠ k ∈ K` choose representatives of the generators in the factors `G_i`. For almost all `i` they satisfy the finitely many relations, and the image of `k` is not trivial.

*`Diff⁺(S¹)`.* By Ghys and Sergiescu, Thompson's group `T` is isomorphic to a subgroup of `Diff⁺(S¹)`. It is finitely presented, infinite and simple, so it is not residually finite.

*Central extensions.* Let `T_0` be a finitely presented perfect infinite group without nontrivial finite quotients, and let `T^ -> T_0` be a central extension, with any kernel. Then `K = [T^, T^]` has the same four properties as `T_0`. Indeed, `T_0` is perfect, so `T^ = KZ` with a central subgroup `Z`, hence `K = [KZ, KZ] = [K, K]`, and `K` maps onto `T_0`. So `K` is a perfect central extension of `T_0`, and its kernel is a quotient of `H_2(T_0; Z)`. This group is finitely generated, since `T_0` is finitely presented. Hence `K` is finitely presented. Let `Q` be a finite quotient of `K`, and `C ⊆ Q` the image of the kernel. Then `C` is central and `Q/C` is a finite quotient of `T_0`, so `Q = C` is abelian. Since `K` is perfect, `Q = 1`.

*The Virasoro group.* It is a central extension of `Diff⁺(S¹)`, or, in another normalization, of the universal cover of `Diff⁺(S¹)`, which is itself a central extension of `Diff⁺(S¹)`. Take the preimage of `T` and apply the last paragraph once or twice. This gives a finitely presented infinite subgroup `K` of the Virasoro group without nontrivial finite quotients. It is not residually finite. So the Virasoro group is not a subgroup of an ultraproduct of finite groups. ∎

## 5. With a completion every Polish group would be a limit

Let `G` be a Polish group, `d` a complete metric that gives its topology, and `π: F -> G` as in Section 2. Write `F = {u_1, u_2, ...}` with `u_1 = 1`, and let `V_m` be the set of all `u_j` with `j ≤ m` and `d(1, π(u_j)) ≤ m/2`. These are finite sets, `V_1 ⊆ V_2 ⊆ ...`, and their union is `F`. Let `q_i: F -> G_i` be a homomorphism onto a finite group that is injective on `V_i`. Let `S_m(G_i) = q_i(V_m)` for `m < i` and `S_m(G_i) = G_i` for `m ≥ i`. Let `d_i(q_i(w), q_i(v)) = d(π(w), π(v))` for `w, v ∈ V_i`, and `d_i = 1` for all other pairs. Then `d_i ≤ m` on `S_m(G_i)`.

Let `D` be a nonprincipal ultrafilter on the positive integers. As `V_m` is finite, every element of `*S_m` is `[q_i(w)]` with one word `w ∈ V_m`. So `*G^loc` is the image of `F` under the injective homomorphism `w ↦ [q_i(w)]`. It is a subgroup, and the distance of `w` and `v` is `d(π(w), π(v))`. This is a pseudometric, and `w ≈ v` holds if and only if `π(w) = π(v)`, which is compatible with the multiplication. Hence `G^loc` is the countable dense subgroup `π(F)` of `G` with the metric `d`, and its completion is `G`. ∎

(Theorem 2.10 of the paper says that the local ultraproduct is a complete metric structure. This is true for each piece `S_m^loc` separately, as in the lemma of Section 1. The example shows that it is not true in general for the union of the pieces as one metric space.)
