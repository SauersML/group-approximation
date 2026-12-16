---
rg: 2
id: sofic-torsion-free-tarski-monsters-exist-proof
kind: route
title: "Iterate cubulated quotients in which a two-generator subgroup becomes everything; the limit is a limit of residually finite groups"
target: sofic-torsion-free-tarski-monsters-exist
requires: [cubulated-quotients-generated-by-a-subgroup]
---

Let `𝒞` be the class of torsion-free non-elementary hyperbolic groups that act properly and cocompactly on a CAT(0) cube complex. Groups in `𝒞` are virtually special by Agol (*The virtual Haken conjecture*, Theorem 1.1, https://arxiv.org/abs/1204.2810), hence residually finite (Haglund–Wise, *Special cube complexes*, Theorem 1.1: a special group embeds in `SL_n(Z)`; a group with a residually finite subgroup of finite index is residually finite).

**Construction.** Let `g_1, g_2, ...` enumerate `G` and `(a_1,b_1), (a_2,b_2), ...` enumerate `G × G`. We construct epimorphisms `G = G_0 -> G_1 -> G_2 -> ...` with `G_i ∈ 𝒞`. Suppose `G_{i-1}` is constructed. Let `Q_i ⊂ G_{i-1}` be the image of `Q ∪ {1, g_1,...,g_i}`, enlarged by any finite set we like. Let `A_i` be the image of `⟨a_i,b_i⟩` in `G_{i-1}`. If `A_i` is non-elementary, let `G_{i-1} -> G_i` be
an epimorphism of `cubulated-quotients-generated-by-a-subgroup` for `A = A_i` and `Q_i`. Otherwise `A_i` is trivial or infinite cyclic, and we put `G_i = G_{i-1}`. In both cases `G_{i-1} -> G_i` is injective on `Q_i`, the image of `A_i` is `G_i` or cyclic, and `C_{G_i}(ā) = image of C_{G_{i-1}}(a)` for `1 ≠ a ∈ Q_i` with image `ā`.

Let `T` be the direct limit and `π_i: G_i -> T` the natural map.

**`T` is torsion-free and `G -> T` is injective on `Q`.** The second statement is clear. If `t ∈ T` is the image of `g_k` and `t^n = 1`, `n ≥ 1`, then the image of `g_k` in some `G_i` satisfies `x^n = 1`, so `x = 1` as `G_i` is torsion-free. So `t = 1`.

**`T` is not cyclic.** Otherwise `T` is finitely presented, so the kernel of the map from the finitely generated group `G` to `T` is the normal closure of a finite set (`G` is finitely generated and `T` finitely presented), this set dies in some `G_i`, and `G_i = T` would be cyclic. But `G_i` is non-elementary.

**Centralisers in `T` are cyclic.** Let `1 ≠ t ∈ T` be the image of `g_k`, and let `x_i` be the image of `g_k` in `G_i`; `x_i ≠ 1`. For `i > k` we have `x_{i-1} ∈ Q_i`, so `C_{G_i}(x_i)` is the image of `C_{G_{i-1}}(x_{i-1})`. By induction `C_{G_i}(x_i)` is the image of `C_{G_k}(x_k)` for all `i ≥ k`. If `y ∈ T` commutes with `t`, lift `y` to `ỹ ∈ G`; for some `i ≥ k` the images of `ỹ` and `g_k` in `G_i` commute, so the image of `ỹ` in
`G_i` lies in the image of `C_{G_k}(x_k)`. Hence `C_T(t) = π_k(C_{G_k}(x_k))`. The centraliser of a nontrivial element in a torsion-free hyperbolic group is infinite cyclic. So `C_T(t)` is cyclic.

**Proper subgroups.** Let `P ≠ 1` be a proper subgroup of `T`, `1 ≠ a ∈ P`. For `b ∈ P` let `(a_i,b_i)` be a pair in `G × G` with images `a, b`. By the construction `⟨a,b⟩` is `T` or cyclic. The first is impossible as `⟨a,b⟩ ≤ P`. So `b` commutes with `a`. Hence `P ≤ C_T(a)`, and `P` is infinite cyclic. So `T` is a torsion-free Tarski monster.

**`T` is LEF.** Fix a finite generating set of `G` and use its images as generators. Let `n ∈ N`. The ball of radius `2n+1` in `G` is finite, so there is `i` such that two elements of this ball have the same image in `T` if and only if they have the same image in `G_i`. As `G_i` is residually finite, there is a finite quotient `E` of `G_i` such that `G_i -> E` is injective on the ball of radius `2n+1` of `G_i`. So `T` and `E` have the same
balls of radius `n`, as marked groups. Hence `T` is a limit of finite groups, that is, LEF. LEF groups are sofic: a finite group acts on itself by free permutations, and this gives permutation models of every ball.

**Continuum many.** Refine the construction: if `A_i = G_{i-1}`, put `G_i = G_{i-1}`. Call stage `i` *active* if `A_i` is non-elementary and `A_i ≠ G_{i-1}`. In every run of the construction there are infinitely many active stages. Otherwise `T = G_i` for some `i`; but `G_i` is infinite and residually finite, so it has a proper subgroup `P` of finite index, which would be infinite cyclic since
`T` is a torsion-free Tarski monster, and `G_i` would be elementary.

At an active stage let `φ_0: G_{i-1} -> G_i` be an epimorphism as in the construction. It is not injective, because `φ_0(A_i) = φ_0(G_{i-1})` and `A_i ≠ G_{i-1}`. Let `1 ≠ y ∈ ker φ_0`. Let `φ_1` be a second epimorphism as in the construction, obtained from the theorem with `Q_i ∪ {y}` in place of `Q_i`; if we choose `φ_1`, then in all later stages we add the image of `y` to the finite sets. So `y`
becomes trivial in every limit that is constructed after the choice `φ_0` at this stage, and stays nontrivial in every limit constructed after the choice `φ_1`. Hence the infinitely many binary choices give `2^aleph_0` different kernels of maps `G -> T`. A given countable group is the image of `G` under only countably many homomorphisms. So the groups `T` belong to `2^aleph_0` isomorphism classes. ∎
