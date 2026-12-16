---
rg: 2
id: rf-frobenius-stable-kazhdan-group-without-t2-proof
kind: route
title: Extend the universal-cover argument for Sp_2g(Z) by the antisymplectic involution, which acts by -1 on the fundamental group of Sp_2g(R)
target: rf-frobenius-stable-kazhdan-group-without-t2
requires: [blsw-real-lattice-frobenius-stability]
---
Items 1--5 below are the numbered items of `blsw-real-lattice-frobenius-stability`
(Bader--Lubotzky--Sauer--Weinberger, J. Anal. Math. 151 (2023), 1--23). All groups to which
stability is applied are finitely presented, so it does not matter whether the target groups are
indexed by their dimension or by a sequence of dimensions.

**Notation.** `J = (0 I; -I 0)` in blocks of size `g`, `G = Sp_2g(R)`, `Gamma^+ = Sp_2g(Z)`, and
`t = diag(I_g, -I_g)`. Then `t` is an integral matrix, `t^2 = 1` and `t^T J t = -J`. So
`eps(t) = -1` and `Gamma = Gamma^+ x| <t>`, with `Gamma^+ = ker(eps)` of index 2.

**1. Basic properties.** `Gamma^+` is finitely presented (Borel--Harish-Chandra). It has (T),
because it is a lattice in `Sp_2g(R)` and `g >= 2` (Kazhdan). Both properties pass from a
subgroup of finite index to the whole group. `Gamma` is residually finite because it is a
subgroup of `GL_2g(Z)`.

**2. The extension.** Let `p : G~ -> G` be the universal cover and `Z_0 = ker p = pi_1(G)`, which
is infinite cyclic and central in `G~`. Conjugation by `t` is an automorphism of the Lie group
`G`. It lifts to a unique automorphism `t~` of `G~`. The square of `t~` lifts the identity, so
`t~^2 = 1`. Put `Gamma~^+ = p^(-1)(Gamma^+)`. It is invariant under `t~`, so we can form

    Gamma~ = Gamma~^+ x| <t~>,    q : Gamma~ -> Gamma,    ker q = Z_0.

*The action on `Z_0`.* `Gamma~^+` centralizes `Z_0`. The element `t~` acts on `Z_0 = pi_1(G)` by
`-1`. Indeed `G` deformation retracts onto its maximal compact subgroup
`K = {(A -B; B A) : A + iB in U(g)}`. Conjugation by `t` preserves `K` and replaces `B` by `-B`,
which is complex conjugation on `U(g)`. The determinant `U(g) -> U(1)` is an isomorphism on
`pi_1` and commutes with complex conjugation, and complex conjugation on `U(1)` is inversion. So
`Gamma` acts on `Z_0`, which is isomorphic to `Z`, through `eps`.

**3. `Gamma~` is Frobenius stable.** `Gamma~` is finitely presented, because it is an extension of
the finitely presented group `Gamma` by the finitely presented group `Z`. `G` is almost simple with
finite centre and real rank `g >= 3`. By item 2 of the citation, `Gamma~^+` has `[T_2]`. Let `V`
be a unitary representation of `Gamma~`. The restriction `H^2(Gamma~; V) -> H^2(Gamma~^+; V)` is
injective: corestriction composed with it is multiplication by the index 2, and `V` is a complex
vector space. So `H^2(Gamma~; V) = 0`. By item 1 of the citation `Gamma~` is Frobenius stable.

**4. `Gamma` is Frobenius stable.** Let `PR` denote the intersection of all subgroups of finite
index. `PR(Gamma~) = PR(Gamma~^+)`: a subgroup of finite index in `Gamma~^+` has finite index
in `Gamma~`, and a subgroup of finite index in `Gamma~` meets `Gamma~^+` in one of finite index.
`Gamma^+` has the congruence subgroup property (Bass--Milnor--Serre, `g >= 2`) and `pi_1(G)` is
infinite. By item 4 of the citation (Deligne), `PR(Gamma~^+)` is a subgroup of finite index in
`Z_0`. So `Z_0` is a normal subgroup of the finitely generated Frobenius stable group `Gamma~`,
`Z_0 cap PR(Gamma~)` has finite index in `Z_0`, and `Gamma~/Z_0 = Gamma` is finitely presented.
By item 3 of the citation, `Gamma` is Frobenius stable.

**5. `H^2(Gamma; C_eps)` is not zero.** By step 2, the extension `1 -> Z_0 -> Gamma~ -> Gamma -> 1`
has a class `k` in `H^2(Gamma; Z_eps)`. Let `k_C` be its image in `H^2(Gamma; C_eps)`. We show
that the restriction of `k_C` to `Gamma^+`, where `eps` is trivial, is not zero. Suppose it is
zero. The central extension `1 -> Z -> Gamma~^+ -> Gamma^+ -> 1` becomes split after pushing it out
along `Z -> C`. The pushout is `E = (Gamma~^+ x C)/{(z,-z) : z in Z}`, a central extension of
`Gamma^+` by `C`. A splitting identifies `E` with `Gamma^+ x C`, and the projection to `C` is a
homomorphism `E -> C` that is the identity on `C`. Its composition with `Gamma~^+ -> E` is a
homomorphism `f : Gamma~^+ -> C` whose restriction to `Z_0 = Z` is the inclusion of `Z` in `C`. So
`f` is not zero. But `Gamma~^+` has `[T_2]`, and in particular
`H^1(Gamma~^+; C) = Hom(Gamma~^+, C) = 0`. This is a contradiction. So `k_C` is not zero. The
argument also shows that `H^2(Gamma^+; C)` is not zero.

**6. Conclusion for `Gamma`.** `C_eps` is a unitary representation without nonzero invariant
vectors, and its second cohomology is not zero. So `Gamma` does not have (T_2).

**7. The free product.** Let `P = Sp_2g(Z) * Z/2` with `g >= 3`. A free product of two finitely
presented residually finite groups is finitely presented and residually finite.
An asymptotic homomorphism of `A * B` is, up to closeness, a pair of asymptotic homomorphisms of
`A` and `B` in the same dimensions. So a free product of two Frobenius stable groups is Frobenius
stable. `Sp_2g(Z)` is Frobenius stable: it has the congruence subgroup property, so item 5 of the
citation applies. The finite group `Z/2` is Frobenius stable by item 1, because its cohomology with
coefficients in complex vector spaces vanishes in positive degrees. Finally
`H^2(A * B; V)` is the direct sum of `H^2(A; V)` and `H^2(B; V)`. Let `V` be the sign character
of `Z/2`, extended by the trivial map on `Sp_2g(Z)`. Then `V` has no nonzero invariant vector, and
`H^2(P; V)` contains `H^2(Sp_2g(Z); C)`, which is not zero by step 5.

`P` does not have (T). Let `Sp_2g(Z)` act on `V'` by a nontrivial irreducible representation of
`Sp_2g(Z/2)`, and let the generator of `Z/2` act by `-1`. Neither factor has a nonzero invariant
vector, so by the Mayer--Vietoris sequence `V'` embeds in `H^1(P; V')`. QED
