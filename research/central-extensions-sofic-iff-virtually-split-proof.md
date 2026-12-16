---
rg: 2
id: central-extensions-sofic-iff-virtually-split-proof
kind: route
title: The free part of the kernel dies virtually or contains Deligne's class, because the second rational cohomology is zero or one-dimensional; the finite part is the known case
target: central-extensions-sofic-iff-virtually-split
requires:
  - finite-by-sl6z-lattice-sofic-iff-rf
  - finite-by-sp10z-lattice-sofic-iff-rf
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
  - sofic-quotients-by-finite-normal-subgroups-are-sofic
---

**Conventions.** `Upsilon` is finitely presented, residually finite and has property (T). A countable group is sofic if and only if its finitely generated subgroups are. Subgroups of sofic groups are sofic, direct products of two sofic groups are sofic, and a group with a sofic subgroup of finite index is sofic (its normal core is sofic with finite quotient; Elek and Szabo, *On sofic groups*, J. Group Theory 9 (2006), 161--171, Theorem 1). Abelian groups and residually finite groups are sofic. For a subgroup `Upsilon_1` of finite index in `Upsilon` let `W_1` be its preimage in `W`; it is the central extension with class `c|Upsilon_1`, and it has finite index in `W`.

## 1. The second rational cohomology

**(1.1)** `H^2(Upsilon,Q) = 0` for a finite-index subgroup of `SL(d,Z)`, `d >= 4`. `H^2(Upsilon,Q)` has dimension one for a finite-index subgroup of `Sp(2g,Z)`, `g >= 3`.

Li and Sun, *Low degree cohomologies of congruence groups*, Sci. China Math. 62 (2019), 2287--2308 (https://arxiv.org/abs/1901.00719; the numbers here are those of version 1 on arXiv), Theorem 1.8: let `G` be the group of real points of a connected reductive group over `Q`, let `Gamma` be a congruence subgroup of its group of rational points, and `F` an irreducible finite-dimensional representation of `G`. Then `F^Gamma ⊗ H^i_ct(G^0;C) -> H^i(Gamma;F)` is an isomorphism for `i < r_G`. Here `G^0` is the common kernel of the `|chi|` for the rational characters `chi`, which is `G` for the two groups below. By their Proposition 5.1 and Table 2, `r_G = d - 1` for `SL(d,R)` and `r_G = g` for `Sp(2g,R)`, `g >= 3`. By the congruence subgroup theorem (Bass, Milnor and Serre) every subgroup of finite index in `SL(d,Z)`, `d >= 3`, or in `Sp(2g,Z)`, `g >= 2`, is a congruence subgroup. Take `F = C` and `i = 2`. (Theorem C of Bader and Sauer, https://arxiv.org/abs/2308.06517, gives the same for all lattices in these groups.) `H^2_c(G,C)` is the second cohomology of the compact dual symmetric space. This is `SU(d)/SO(d)`, which has `H^2(.,C) = 0` for `d >= 3`, or `Sp(g)/U(g)`, which has `H^2(.,C) = C`.

**(1.2)** Let `e` be the class of Deligne's extension `E_g` in `H^2(Sp(2g,Z),Z)`. For every `Upsilon` of finite index in `Sp(2g,Z)`, `g >= 3`, the image of `e|Upsilon` in `H^2(Upsilon,Q)` is not `0`, so it spans this space.

Suppose that it is `0`. Then `e|Upsilon` is a torsion class, and by (1.3) it vanishes on a subgroup `Upsilon'` of finite index. So `E_g` has a finite-index subgroup isomorphic to `Z x Upsilon'`. This group has an infinite abelian quotient. But `E_g` is a lattice in the universal covering group of `Sp(2g,R)`, which has property (T) (Bekka, de la Harpe and Valette, *Kazhdan's property (T)*, Theorems 1.7.1 and 3.5.4), and (T) passes to finite-index subgroups, which then have finite abelianization.

**(1.3)** Let `x` be a torsion element of `H^2(Upsilon,Z^r)`. Then `x` vanishes on a subgroup of finite index. It is enough to treat `r = 1`. If `nx = 0`, `n >= 1`, then the exact sequence of `0 -> Z -> Z -> Z/n -> 0` gives a homomorphism `y : Upsilon -> Z/n` whose image under the connecting map is `x`. By naturality `x` vanishes on the kernel of `y`.

As `Upsilon` is finitely presented, `H^2(Upsilon,Z)` is finitely generated: it is an extension of the dual of the finitely generated group `H_2(Upsilon,Z)` by the finite group `Ext(H_1(Upsilon,Z),Z)`. So `H^2(Upsilon,Z) ⊗ Q = H^2(Upsilon,Q)`, and an element of `H^2(Upsilon,Z^r)` is torsion if and only if its image in `H^2(Upsilon,Q^r)` is `0`.

## 2. If the extension splits virtually

Let `c|Upsilon' = 0`. Then the preimage of `Upsilon'` is isomorphic to `A x Upsilon'`. This is sofic, and it has finite index in `W`. So `W` is sofic. If `A` is finitely generated, then `A x Upsilon'` is residually finite, and so is `W`.

## 3. Reduction to finitely generated kernels

Let `W` be sofic. As `Upsilon` is finitely generated, there is a finitely generated subgroup `W_0` of `W` that maps onto `Upsilon`. Let `A_0` be the intersection of `A` and `W_0`. As `Upsilon` is finitely presented, `A_0` is the normal closure of a finite set in `W_0`. It is central, so it is finitely generated. `W_0` is sofic. If the extension `W_0` of `Upsilon` by `A_0` splits over `Upsilon'`, then so does `W`, by the same section. So in the proof that soficity implies virtual splitting we may assume that `A` is finitely generated.

## 4. Finitely generated kernels: the torsion case

Let `A = Z^r x F` with `F` finite, and `c = (a,f)` with `a in H^2(Upsilon,Z^r)`, `f in H^2(Upsilon,F)`.

**(4.1)** If `W` is sofic and `a` is a torsion class, then the extension splits virtually.

By (1.3) there is `Upsilon_1` of finite index with `a|Upsilon_1 = 0`. So `W_1` has class `(0, f|Upsilon_1)`, that is, `W_1` is isomorphic to `Z^r x V`, where `V` is the central extension of `Upsilon_1` by `F` with class `f|Upsilon_1`. `V` is sofic, as a subgroup of `W`. By `finite-by-sl6z-lattice-sofic-iff-rf` or `finite-by-sp10z-lattice-sofic-iff-rf` it is residually finite. So `V` has a subgroup `V'` of finite index that meets the finite group `F` trivially. `V'` maps isomorphically onto a subgroup `Upsilon'` of finite index in `Upsilon_1`, and the inverse map splits `V` over `Upsilon'`. So `f|Upsilon' = 0`, and `c|Upsilon' = 0`.

For `SL(d,Z)` the class `a` is always torsion, by (1.1). This proves item 1 for `SL(d,Z)`, with Sections 2 and 3.

**Item 4.** Let `A` be torsion-free and `Upsilon` of finite index in `SL(d,Z)`, `d >= 4`. For `W_0` and `A_0` as in Section 3 (soficity was not used in their construction) `A_0` is free abelian of finite rank, and by (1.1) and (1.3) `W_0` splits virtually. So `W` splits virtually, and it is sofic by Section 2.

## 5. The case of Sp(2g,Z) in which a is not torsion

**(5.1)** Let `Upsilon` have finite index in `Sp(2g,Z)`, `g >= 5`, let `A = Z^r x F`, and let `a` be a class of infinite order. Then `W` is not sofic.

By (1.2) the image of `a` in `H^2(Upsilon,Q^r)` is `v ⊗ e` with `v in Q^r`, `v != 0`. Choose `k >= 1` with `u = kv in Z^r`. Then `ka - u ⊗ e` is a torsion class in `H^2(Upsilon,Z^r)`; here `u ⊗ e` is the image of `e|Upsilon` under the homomorphism `j_u : Z -> Z^r`, `1 -> u`. By (1.3) there is `Upsilon_1` of finite index with `ka = u ⊗ e` on `Upsilon_1`.

Suppose that `W` is sofic. Then so are `W_1` and, by `sofic-quotients-by-finite-normal-subgroups-are-sofic`, `W_1/F`. This is the central extension of `Upsilon_1` by `Z^r` with class `a|Upsilon_1`.

For an injective homomorphism `j : B -> B'` of abelian groups and a central extension `D` of `Upsilon_1` by `B`, the pushout `D' = (D x B') / {(b, j(b)^(-1))}` is the central extension by `B'` whose class is the image of the class of `D`. The map `D -> D'` is injective, and its image is normal with quotient `B'/j(B)`.

Let `P` be the pushout of `W_1/F` along multiplication by `k` on `Z^r`. It contains `W_1/F` with finite index `k^r`, so it is sofic. Its class is `ka = u ⊗ e` on `Upsilon_1`. So `P` is isomorphic to the pushout along `j_u` of the preimage `E'` of `Upsilon_1` in `E_g`. As `u != 0`, `j_u` is injective, and `E'` is isomorphic to a subgroup of `P`. So `E'` is sofic. It has finite index in `E_g`, so `E_g` is sofic. This contradicts item 1 of `thom-deligne-extensions-nonsofic-in-genus-at-least-5`.

**Item 1 for Sp(2g,Z).** Let `W` be sofic and `A` finitely generated, as we may assume by Section 3. By (5.1) `a` is torsion, and (4.1) applies. The converse is Section 2. If `A` is finitely generated and `W` is residually finite, then `W` is sofic, so the extension splits virtually; the converse is in Section 2.

**Item 3.** `A ⊗ Q` is a vector space over `Q`, and `H^2(Upsilon, A ⊗ Q) = H^2(Upsilon,Q) ⊗ A`, because `Upsilon` is finitely presented with a finitely generated `H_2`. Let `W_0` and `A_0` be as in Section 3; soficity was not used in their construction. Then `A_0 ⊗ Q -> A ⊗ Q` is injective, and `v` is the image of the class of `W_0` in `H^2(Upsilon, A_0 ⊗ Q)`. If `v != 0`, then this class is not `0`, so the free part of the class of `W_0` has infinite order. By (5.1) `W_0` is not sofic, and so `W` is not sofic.

## 6. Homomorphisms to sofic groups

Let `A` be finitely generated and `R` the intersection of all finite-index subgroups of `W`. As `Upsilon` is residually finite, `R` is contained in `A`. `W/R` is residually finite by definition.

Let `f : W -> S` be a homomorphism to a sofic group, and let `B` be the intersection of `A` and `ker f`. The kernel of `W -> Upsilon x S` is `B`. So `W/B` is sofic. It is a central extension of `Upsilon` by the finitely generated group `A/B`. By item 1 it is residually finite. So `R` is contained in `B`, and `f` factors through `W/R`. QED
