---
rg: 2
id: fournier-facio-quotients-can-be-omega-nonsofic-proof
kind: route
title: "P is bounded in every acylindrical action of a quotient of E in which it embeds, so it survives small cancellation; and a copy of a whole Fournier-Facio group inside P stays non-sofic in every quotient in which S survives"
target: fournier-facio-quotients-can-be-omega-nonsofic
requires: []
---

Sources. **[FF]** and **[E]**: the papers of Fournier-Facio and Ersoy named in the claim. **[H]** M. Hull, *Small cancellation in acylindrically hyperbolic groups*, https://arxiv.org/abs/1308.4345. **[O]** D. Osin, *Acylindrically hyperbolic groups*, https://arxiv.org/abs/1304.1246.

- ([O], Theorem 1.1) A group that acts acylindrically on a hyperbolic space and contains no loxodromic element has bounded orbits.
- ([H], Lemma 2.8, from Dahmani–Guirardel–Osin; see also [O], Corollary 6.9) If a group acts acylindrically on a hyperbolic space, the centraliser of a loxodromic element is virtually cyclic. (In an acylindrical action every loxodromic element satisfies the condition WPD of that lemma.)
- ([FF], Proposition 1.2) Let `Γ' ≤ G'` be infinite groups with property (T), `G' = ⟨Γ', t_1,...,t_m⟩` with `t_iΓ't_i^{-1} ⊂ Γ'` for all `i`. Let `J ≤ G'` be finitely generated with `[Γ',J] = Γ' ∩ J = 1` and `t_1Jt_1^{-1} ⊂ Γ'`. If `G'` is sofic, then `J` is LEF.
- A finitely presented infinite simple group is not LEF, since finitely presented LEF groups are residually finite ([FF], end of Section 2).

## 1. The chain

**Lemma 1.** Let `π` be a homomorphism from `E` to a group with `π(S) ≠ 1`, such that `Γ = π(P)` is non-sofic. Then `π(E)` is ω-non-sofic.

*Proof* (as [E], Proposition 5.5). `S` is simple, so `π` is injective on `S`. Let `t = π(u_1)`. Then `tΓt^{-1} = π(P_1) ≤ Γ`. If this were all of `Γ`, then `π(S) ≤ Γ` would commute with `Γ`, so it would be abelian; but `π(S) ≅ S` is not. So `Γ > tΓt^{-1} > t^2Γt^{-2} > ...` is strictly descending, and all terms are isomorphic to `Γ`. ∎

## 2. Proof of (a)

**Lemma 2.** Let `φ: E -> G` be a homomorphism that is injective on `P`, and let `G` act acylindrically on a hyperbolic space. Then `φ(P)` has bounded orbits.

*Proof.* Suppose that `φ(P_1)` contains a loxodromic element. Its centraliser contains `φ(P_2) ≅ P`, which is not virtually cyclic, since `P` contains `Z^2`. This is a contradiction. So `φ(P_1)` has bounded orbits, and so has its conjugate `φ(P) = φ(u_1)^{-1}φ(P_1)φ(u_1)`. ∎

Let `F = E * H`. In the proof of [H], Corollary 7.4, the common quotient `Q` of `E` and `H` is obtained by applying Theorem 7.1 there twice, first to `F` with a finite generating set of `E` and then to the resulting group with a finite generating set of it; and Theorem 7.1 is proved by adding one relator after the other. So there is a finite sequence of epimorphisms

    F = F_0 -> F_1 -> ... -> F_r = Q,

and for each `i < r` there is a generating set `𝒜_i` of `F_i` such that the Cayley graph `Cay(F_i,𝒜_i)` is hyperbolic, `F_i` acts on it acylindrically, and `F_i -> F_{i+1}` is injective on the ball of radius `N_i` about 1 in this graph. In detail: Hull chooses infinite cyclic subgroups `⟨f_1⟩, ⟨f_2⟩ ≤ E` and `⟨h_1⟩, ⟨h_2⟩ ≤ H` that together are hyperbolically embedded in `F`. In each step their images form a hyperbolically embedded family `ℋ_i` in `F_i` with respect to some `X_i`; by [H], Lemma 3.4 and Theorem 3.11, `X_i` can be taken to contain the next element `t` that is to be put into the subgroup, and such that `F_i` acts acylindrically on `Cay(F_i,X_i ⊔ ℋ_i)`; put `𝒜_i = X_i ⊔ ℋ_i`. For every
`N_i`, Lemma 4.4 there gives a relator `t^{-1}W`, `W` a word in `h_1,h_2` in the first application and in `f_1,f_2` in the second, for which `F_i -> F_{i+1}` is injective on the ball of radius `N_i` and the family stays hyperbolically embedded. So `N_i` can be prescribed after `F_i` and `𝒜_i` are known. We choose `N_i` successively. Suppose that `E -> F_i` is injective on `P`; for `i = 0` this is clear. By Lemma 2 the image of `P` in `F_i` is contained in a ball about 1 in `Cay(F_i,𝒜_i)`. Let `N_i` be at least its radius. Then
`E -> F_{i+1}` is injective on `P`. So `π: E -> Q` is injective on `P`.

The other properties of `Q` do not depend on the `N_i` ([FF], Section 2): `Q` is finitely presented, since finitely many relators are added to `F`; it is torsion-free by [H], Theorem 7.1 (e); it has property (T) as a quotient of `H`; and `π(S) ≅ S`.

`P` contains every finitely presented torsion-free group, among them a non-sofic one ([FF], Theorem 1.3), and subgroups of sofic groups are sofic. So `Γ ≅ P` is non-sofic, and Lemma 1 proves (a).

## 3. Proof of (b)

Carry out the construction once, with any choice of the subgroup and with any final quotient. This gives a finitely presented torsion-free group `Q_0` with property (T) and, by [FF], Section 2, a subgroup `Γ_0` with property (T), elements `s_1, s_2`, and a subgroup `S_0 ≤ Γ_0` that is finitely presented, infinite and simple, such that

    Q_0 = ⟨Γ_0, s_1, s_2⟩,   s_iΓ_0s_i^{-1} ⊂ Γ_0,   [Γ_0, s_1^{-1}S_0s_1] = 1.

The group `P × P × Q_0` is finitely presented and torsion-free, so there is an embedding `j: P × P × Q_0 -> P`. Let `P_1`, `P_2` be the images of the first two factors and `S = j(S_0)`. This is an allowed choice of the subgroup `P_1 × P_2 × S ≤ P`. Identify `Q_0` with `j(Q_0) ≤ P`, so `S_0 = S`.

Let `π` be a homomorphism from `P` to a group with `π(S) ≠ 1`. Then `π` is injective on `S`. Put `G' = π(Q_0)`, `Γ' = π(Γ_0)`, `t_i = π(s_i)`, `J = π(s_1^{-1}Ss_1)`. We check the hypotheses of [FF], Proposition 1.2. `Γ'` is infinite, since it contains `π(S) ≅ S`. `Γ'` and `G'` have property (T) as quotients of `Γ_0` and `Q_0`. `G' = ⟨Γ',t_1,t_2⟩` and `t_iΓ't_i^{-1} ⊂ Γ'`. `J` is conjugate to `π(S)`, so `J ≅ S`; it is finitely generated, and
`t_1Jt_1^{-1} = π(S) ⊂ Γ'`. `[Γ',J] = 1`. So `Γ' ∩ J` is contained in the centre of `J`, which is trivial.

As `J ≅ S` is not LEF, `G'` is not sofic. `G' ≤ π(P)`, so `π(P)` is not sofic. If `E` is the double HNN extension for this choice of the subgroup, and `π` is defined on `E`, then Lemma 1 shows that `π(E)` is ω-non-sofic. This proves (b).

## 4. Proof of (c)

Let `Λ`, `Λ_1 × Λ_2 × S` be as in (c), and let `j: Λ × Λ × S -> Λ` be the corresponding embedding. Let `P_0` be a finitely presented torsion-free group with property (T) that contains every finitely presented torsion-free group. `P = P_0 × Λ` has the same properties. Let `p: P -> Λ` be the projection. As `P × P × S` is finitely presented and torsion-free, it has an embedding `i_0` in `P_0`. The map

    i: P × P × S -> P_0 × Λ,   (x,y,s) ↦ (i_0(x,y,s), j(p(x),p(y),s)),

is an injective homomorphism. Let `P_1, P_2, S` be the images of the factors, and `E` the double HNN extension, `u_1xu_1^{-1} = i(x,1,1)`, `u_2yu_2^{-1} = i(1,y,1)`. Let `E_Λ` be the double HNN extension of `Λ` with `v_1xv_1^{-1} = j(x,1,1)`, `v_2yv_2^{-1} = j(1,y,1)`. Since `p(i(x,y,s)) = j(p(x),p(y),s)`, the map `p` extends to an epimorphism `E -> E_Λ`, `u_i ↦ v_i`. It is injective on the third factor, because `j` is.

[FF], Section 2, applies to `E_Λ`: for the existence of the final quotient it uses of `P` only that `P` is finitely presented, torsion-free and contains `P_1 × P_2 × S`. So `E_Λ` has a finitely presented torsion-free quotient `Q` with property (T). The proof of injectivity in (a) applies too: of `P` it uses only that `P` contains `Z^2`, and `Λ` contains `Z^2`, since `Λ` is torsion-free and infinite and contains `Λ × Λ`. So `Q` can be chosen such that `E_Λ -> Q` is injective on `Λ`. Let `π` be the composition `E -> E_Λ -> Q`. Then `π(P)` is the image of `Λ`, so it is isomorphic to `Λ`, and
`π(S) ≠ 1`. ∎
