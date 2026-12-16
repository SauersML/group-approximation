---
rg: 2
id: wise-large-powers-conjecture-with-torsion-proof
kind: route
title: "Put an element f of order 3 whose death gives an arbitrary finitely presented group into a virtually special hyperbolic group, and let g invert f; then every odd power of g kills f"
target: wise-large-powers-conjecture-with-torsion
requires: [power-quotients-of-virtually-special-groups]
---

## (a)

Let `Γ = ⟨x_1,...,x_k | r_1,...,r_s⟩`, `k, s ≥ 1`, where the `r_j` are words in the free group `F_k`, possibly trivial.

**Step 1: a virtually special hyperbolic group `G_1` with an element `f` of order 3 such that `G_1/⟨⟨f⟩⟩ ≅ Γ`.** Let `A = F_k * ⟨f | f^3⟩`, `x = x_1`. Let `M ≥ 10`, and for `1 ≤ j ≤ s` let

    R_j = r_j · (x^{a_{j,1}} f x^{-a_{j,1}}) (x^{a_{j,2}} f x^{-a_{j,2}}) ... (x^{a_{j,M}} f x^{-a_{j,M}}),   a_{j,1} = 0.

Let `L` be the maximum of the lengths of the `r_j`. Choose the integers `a_{j,m}` such that the numbers `e_{j,m} = a_{j,m+1} − a_{j,m}`, `1 ≤ j ≤ s`, `1 ≤ m < M`, are positive and pairwise distinct, and such that the numbers `a_{j,M}`, `1 ≤ j ≤ s`, differ by more than `2L` from each other and from all `e_{j',m}`, and are larger than `L`. (For example, take very fast growing `e_{j,m}`, ordered lexicographically by `(j,m)`, starting above `10L+10`, each more than twice the sum of all earlier ones. Then `e_{j,M−1} + 2L < a_{j,M} < e_{j+1,1} − 2L`, because `a_{j,M}` is the sum of the `e_{j,m}`, and `M ≥ 3`.) As a cyclic word in the free
product `F_k * ⟨f⟩`, `R_j` has the normal form

    c_{j,0} f c_{j,1} f ... c_{j,M−1} f,   c_{j,0} = x^{-a_{j,M}} r_j,   c_{j,m} = x^{e_{j,m}} for m ≥ 1,

with `2M` syllables. All `c_{j,m}` are nontrivial, and `c_{j,m} ≠ c_{j',m'}^{±1}` for `(j,m) ≠ (j',m')`: the length of `c_{j,0}` differs from `a_{j,M}` by at most `L`, so the lengths of all these elements of `F_k` are different. Also `c_{j,m} ≠ c_{j,m}^{-1}`, since `F_k` is torsion-free.

*Small cancellation.* Let `p` be a piece: a common initial part of two different elements of the set of cyclic conjugates of the `R_j^{±1}`, where an initial part may end inside a syllable, and the first syllable may be a part of a syllable of `R_j^{±1}`. If `p` contained a complete syllable `c_{j,m}^{±1}` of the first word between two syllables `f^{±1}`, this would also be a complete syllable of the second word. By the above, the two words would then be the same cyclic conjugate of the same `R_j^{±1}`. So `p` has at most 3 syllables: a part of some `c^{±1}`, one `f^{±1}`, and a part of some `c^{±1}`. As
`3 < 2M/6` for `M ≥ 10`, the relators `R_1,...,R_s` satisfy the condition `C'(1/6)` over the free product `A`.

Let `G_1 = A/⟨⟨R_1,...,R_s⟩⟩`. The factors embed in `G_1` (Lyndon–Schupp, *Combinatorial group theory*, Chapter V, Corollary 9.4), so `f` has order 3 in `G_1`. `G_1` is hyperbolic, because the free factors are (Pankrat'ev; see Theorem 2.2 in the following paper). By Martin–Steenbock, *A combination theorem for cubulation in small cancellation theory over free products* (https://arxiv.org/abs/1409.3678, main theorem), it acts properly and cocompactly on a CAT(0) cube complex. So it is virtually special by Agol's theorem. If `f` is killed, `R_j` becomes `r_j`. So `G_1/⟨⟨f⟩⟩ ≅ Γ`.

**Step 2: the group `G`.** Let `G = ⟨G_1, g | gfg^{-1} = f^{-1}⟩`, an HNN extension with finite associated subgroups `⟨f⟩`, `⟨f⟩`. It is hyperbolic (Bestvina–Feighn). It acts properly and cocompactly on a CAT(0) cube complex: let `G_1` act on `X_1`; the finite group `⟨f⟩` fixes a point of `X_1`, and after a cubical subdivision a vertex `p`. Take the tree of spaces over the Bass–Serre tree of the HNN extension whose vertex spaces are copies of `X_1`, and in which the edge between the vertex groups `γG_1γ^{-1}` and `γg^{-1}G_1gγ^{-1}` is a segment of length 1 that joins `γp` to `γg^{-1}p`, with stabiliser
`γ⟨f⟩γ^{-1}`. So `G` is virtually special by Agol's theorem, and even virtually compact special, since the action is cocompact. The element `g` has infinite order.

**Step 3: odd powers.** Let `n` be odd. In `G/⟨⟨g^n⟩⟩` we have `f = g^nfg^{-n} = f^{(-1)^n} = f^{-1}`, so `f^2 = 1`, and `f = f^3 · f^{-2} = 1`. Hence

    G/⟨⟨g^n⟩⟩ = ⟨G_1, g | f = 1, g^n = 1⟩ = Γ * Z/n.

**Step 4: the example.** Let `Γ = V`, a finitely presented infinite simple group with elements of finite order, that contains `Z^2`. `V` has no proper subgroup of finite index. So a finite-index subgroup of `V * Z/n` contains `V`, it is not torsion-free, and `V * Z/n` is not residually finite. It is not hyperbolic, since it contains `Z^2`. A virtually special hyperbolic group is virtually torsion-free and residually finite. This proves (a). A single element of infinite order is an independent set, so (1), (2) and (4) of the conjecture fail for `r = 1` and all odd `n`.

## (b)

Let `E(g_i) = ⟨z_i⟩` and `g_i = z_i^{k_i}`, `k_i ≥ 1`. Then `E(z_i) = ⟨z_i⟩`, and `g_i^{n_i} = z_i^{k_in_i}`. For `i ≠ j` the groups `⟨z_i⟩` and `⟨z_j⟩` are not conjugate, as the elements `g_i` are independent. So by `power-quotients-of-virtually-special-groups`, applied to the `z_i`, `Ḡ` is non-elementary, hyperbolic and virtually special for all large `n_i`. This is (4). (1) and (2) follow, since the fundamental group of a compact special cube complex is torsion-free and embeds in `SL_m(Z)` for some `m` (Haglund–Wise, *Special cube complexes*, Theorem 1.1). (3): some finite-index subgroup of `Ḡ` has an epimorphism to `Z` (Haglund–Wise, loc. cit., Theorem 1.5). A group with an epimorphism to `Z` is an HNN extension. ∎
