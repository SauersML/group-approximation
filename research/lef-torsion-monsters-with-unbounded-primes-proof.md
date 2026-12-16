---
rg: 2
id: lef-torsion-monsters-with-unbounded-primes-proof
kind: route
title: "Alternate two kinds of quotients inside a class of virtually special hyperbolic groups: a two-generator subgroup becomes everything; a power of a maximal cyclic element with prime exponent dies"
target: lef-torsion-monsters-with-unbounded-primes
requires: [virtually-special-olshanskii-quotients, power-quotients-of-virtually-special-groups]
---

## 1. The class 𝒯

Let `𝒯` be the class of non-elementary virtually special hyperbolic groups `G` with the following properties.

- (T1) Every element `a ≠ 1` of finite order has odd prime order, and `C_G(a) = ⟨a⟩`.
- (T2) If `q`, `q'` are orders of nontrivial elements of finite order of `G`, then `q'` does not divide `q − 1`.

Let `π(G)` be the set of the orders of nontrivial elements of finite order. It is finite, since a hyperbolic group has finitely many conjugacy classes of elements of finite order. Torsion-free groups as in the theorem belong to `𝒯` (Agol, *The virtual Haken conjecture*, Theorem 1.1).

**Lemma 1.** Let `G ∈ 𝒯`. (a) Every nontrivial finite subgroup of `G` has prime order. (b) Every infinite virtually cyclic subgroup of `G` is infinite cyclic. (c) If `A ≤ G` is non-elementary, then no nontrivial finite subgroup of `G` is normalised by `A`.

*Proof.* (a) Let `F ≠ 1` be a finite subgroup, `q` a prime divisor of `|F|`, and `S` a Sylow `q`-subgroup of `F`. For `1 ≠ z` in the centre of `S` we have `S ≤ C_G(z) = ⟨z⟩`, so `|S| = q` and `C_F(S) = S`. `N_F(S)/S` embeds in `Aut(S)`, so its order divides `q − 1`. A prime divisor `q'` of this order is the order of an element of `F` and divides `q − 1`, against (T2). So `N_F(S) = S`, and by Burnside's transfer theorem `F` has a normal subgroup `K_q` with `F/K_q ≅ S`. The intersection of the groups `K_q`, over all prime divisors `q` of `|F|`, has order prime to `|F|`, so it is trivial. Hence `F` is abelian, and
`F ≤ C_G(z) = ⟨z⟩`.

(b), (c) Let `F` be a finite subgroup normalised by an infinite subgroup `A`. A subgroup of finite index in `A` centralises `F`. So `F = 1`, because `C_G(a)` is finite for `1 ≠ a ∈ F`. This proves (c). An infinite virtually cyclic group without nontrivial finite normal subgroup is infinite cyclic or infinite dihedral, and `G` has no elements of order 2. ∎

**Lemma 2.** Let `G ∈ 𝒯`, `A ≤ G` non-elementary, `Q ⊂ G` finite. There is an epimorphism `φ: G -> Ḡ` with `Ḡ ∈ 𝒯`, `φ(A) = Ḡ`, `π(Ḡ) = π(G)`, that is injective on `Q`.

*Proof.* Add to `Q` representatives of the conjugacy classes of elements of finite order, and apply `virtually-special-olshanskii-quotients` (a) with `k = 1`, `H_1 = A`; `E_G(A) = 1` by Lemma 1 (c). Every element of finite order of `Ḡ` is conjugate to `φ(a)` for some `a ∈ Q` of finite order (part 4 there). As `ker φ` is torsion-free, `φ(a)` has the same order as `a`, and `C_Ḡ(φ(a)) = φ(C_G(a)) = ⟨φ(a)⟩` (part 3 there) for `a ≠ 1`. ∎

**Lemma 3.** Let `G ∈ 𝒯`, `x ∈ G` of infinite order, `Q ⊂ G` finite. There is `h ∈ G` with `x ∈ ⟨h⟩` such that for infinitely many primes `p` larger than all elements of `π(G)` the group `Ḡ = G/⟨⟨h^p⟩⟩` belongs to `𝒯`, `π(Ḡ) = π(G) ∪ {p}`, the image of `h` has order `p`, and `G -> Ḡ` is injective on `Q`.

*Proof.* `E(x) = ⟨h⟩` is infinite cyclic by Lemma 1 (b), and `E(h) = E(x)`. Let `m` be the product of the elements of `π(G)`, an odd number. By Dirichlet's theorem there are infinitely many primes `p ≡ 2 mod m`; for them `p ≢ 1 mod q` for all `q ∈ π(G)`. Let `p` be so large that also `p > q` for `q ∈ π(G)`, and `p ≥ n_0` in `power-quotients-of-virtually-special-groups`, for `G`, `Q`, `r = 1` and `h_1 = h`. By that theorem `Ḡ` is non-elementary and virtually special, and every `ḡ ≠ 1` of finite order in `Ḡ` either has order `p`, and `C_Ḡ(ḡ)` is conjugate to `⟨h̄⟩`, which is cyclic of order `p`, so
`C_Ḡ(ḡ) = ⟨ḡ⟩`; or it is the image of an element of finite order of `G`, which has the same order because the kernel is torsion-free, and `C_Ḡ(ḡ) = ⟨ḡ⟩`. So (T1) holds, and `π(Ḡ) = π(G) ∪ {p}`. (T2) holds by the choice of `p`: `q` does not divide `p − 1`, `p` does not divide `q − 1` as `p > q`, and `p` does not divide `p − 1`. ∎

## 2. The construction

Let `G` and `Q` be as in the theorem. Let `g_1, g_2,...` enumerate `G`, and `(a_1,b_1), (a_2,b_2),...` enumerate `G × G`. We construct epimorphisms

    G = G_0 -> G_1 -> G_2 -> ...,   G_i ∈ 𝒯,

primes `p_1 < p_2 < ...`, and elements `h_i ∈ G_{2i}` of order `p_i`. Let `Q_j ⊂ G_j` be the image of `Q ∪ {g_1,...,g_j}` together with the images of all `h_i`, `2i ≤ j`, and 1. Let `i ≥ 1`.

- *Step `2i − 1`.* Let `A` be the image of `⟨a_i,b_i⟩` in `G_{2i−2}`. If `A` is non-elementary, let `G_{2i−2} -> G_{2i−1}` be as in Lemma 2 for `A` and `Q_{2i−2}`. Otherwise let `G_{2i−1} = G_{2i−2}`.
- *Step `2i`.* Let `x` be the image of `g_i` in `G_{2i−1}` if this has infinite order; otherwise let `x` be any element of infinite order of `G_{2i−1}`. Let `G_{2i−1} -> G_{2i}` be as in Lemma 3 for `x` and `Q_{2i−1}`, with a prime `p_i` that is larger than all elements of `π(G_{2i−1})`, and let `h_i` be the image of the element `h` of that lemma.

Let `T` be the direct limit. All maps `G_j -> T` are surjective, `π(G_{2i}) = π(G_{2i+1}) = {p_1,...,p_i}`, and `Q_j -> T` is injective, because `Q_j -> G_{j+1}` is injective with image in `Q_{j+1}`, and so on. In particular 4. holds.

**`T` is a torsion group, and the orders of its nontrivial elements are exactly the primes `p_1, p_2,...`** Let `1 ≠ t ∈ T` be the image of `g_i`. By step `2i` the image of `g_i` in `G_{2i}` has finite order: if `x` is the image of `g_i`, then `x ∈ ⟨h⟩` and `h^{p_i} ↦ 1`. The image is not trivial, so it has prime order in `{p_1,...,p_i}`, and so has `t`. Conversely, the image of `h_i` in `T` is not trivial, so it has order `p_i`. This proves 2.

**Centralisers.** Let `1 ≠ t ∈ T` be the image of `g ∈ G`, and let `y ∈ T` commute with `t`. Let `y` be the image of `g' ∈ G`. For all large `j` the image `g_{(j)}` of `g` in `G_j` has finite order, it is not trivial, and it commutes with the image of `g'`. By (T1) the image of `g'` is in `⟨g_{(j)}⟩`. So `y ∈ ⟨t⟩`. Hence `C_T(t) = ⟨t⟩`.

**Proper subgroups.** Let `P ≠ 1` be a proper subgroup of `T`, `1 ≠ a ∈ P`, `b ∈ P`. Let `(a_i,b_i)` have the image `(a,b)`. If the image `A` of `⟨a_i,b_i⟩` in `G_{2i−2}` were non-elementary, then `A` would be mapped onto `G_{2i−1}`, and `⟨a,b⟩ = T`, which is impossible. So `A` is elementary, and cyclic by Lemma 1 (a), (b). So `a` and `b` commute, and `b ∈ C_T(a) = ⟨a⟩`. Hence `P = ⟨a⟩` has prime order.

**`T` is infinite and simple.** `T` contains elements of infinitely many different orders, so it is infinite. Let `P ≠ 1` be a proper normal subgroup, `P = ⟨a⟩`. Then `T/C_T(a)` embeds in the finite group `Aut(P)`, and `C_T(a) = P` is finite, a contradiction. This proves 1.

**`T` is LEF.** Use the images of a finite generating set of `G` as generators. Let `n ∈ N`. As the ball of radius `2n+1` in `G` is finite, there is `j` such that two elements of this ball have the same image in `T` if and only if they have the same image in `G_j`. `G_j` is virtually special, so it is residually finite (by Haglund–Wise, *Special cube complexes*, Theorem 1.1, a subgroup of finite index embeds in `SL_n(Z)`), and it has a finite quotient `E` such that `G_j -> E` is injective on the ball of radius `2n+1`. So the balls of radius `n` in `T` and `E` are isomorphic as marked groups. So `T` is a limit of finite groups. LEF groups are sofic: a finite group acts on itself by translations, which move every
point.

**Continuum many.** By Lemma 3 there are in each step `2i` at least two possible primes `p < p'`. We follow both choices, and make all later primes larger than `p'`. This gives a binary tree of constructions. If two branches separate at the step `2i`, with primes `p < p'`, then `p` is the order of an element of the first limit but not of the second: the primes that were chosen before are smaller than `p`, and `p'` and all later ones are larger. So different branches give groups with different sets of orders of elements, and there are `2^aleph_0` branches. ∎
