---
rg: 2
id: k2-of-char-p-group-ring-of-torsion-free-amalgam-proof
kind: route
title: Compare the homology and the K-theory of the amalgam; the difference is a Nil group, a module over the Witt vectors of F_p
target: k2-of-char-p-group-ring-of-torsion-free-amalgam
requires:
  - torsion-free-fp-sofic-perfect-compression-pair
  - self-similar-wreath-amalgams-are-fp
  - farrell-jones-groups-inheritance
  - vogel-k-theory-of-pure-pushouts
  - weibel-witt-modules-on-graded-k-theory
---

`K(R)` is the nonconnective K-theory spectrum of a ring `R`, and `H_n(-; K(F))` the homology theory of `K(F)`. `P`, `Q`, `M`, `phi`, `K_n`, `C`, `W` are as in the pages on `N`; `X_+` has six elements.

**1. The edge and vertex groups are Farrell--Jones groups.** Let `C_n = (P * P')/K_n`. As `phi` is onto and `K_(n+1) = phi^-1(K_n^X)`, `C_(n+1)` is isomorphic to `C_n wr_X P`. This contains `C_n^X x (P n M)` with finite index, because `P n M` acts trivially on `X`. `C_0 = P * P'` is a free product of virtually abelian groups. By
the closure properties in `farrell-jones-groups-inheritance` (virtually solvable groups, free products, finite direct products, overgroups of finite index), all `C_n` are Farrell--Jones groups. `C` is the directed colimit of the `C_n`, so it is one. So are `C x C` and `W`, which contains `C^6 x M` with finite index. They are torsion-free, and
`F` is a regular ring. So the assembly maps

    H_n(BG; K(F)) -> K_n(F[G]),     G = C x C, W,                                    (1)

are isomorphisms for all `n in Z`.

**2. The amalgam.** Let `E = C x C`, `A = F[E]`, `B_i = F[W_i]`, `R = F[N]`. Then `R` is the pushout of `B_1 <- A -> B_2`. The inclusion `A -> B_i` is pure: `F[W_i - E]` is a complement as an `A`-bimodule. `B_i` is a free left `A`-module. By Theorem 2 of `vogel-k-theory-of-pure-pushouts` there are a left-flat bimodule `S` over `A x A` and an isomorphism

    K_2(R) = pi_2(K') + pi_2(Omega^-1 Nil(A x A, S)),                                 (2)

where `K'` is the cofiber of `K(A) -> K(B_1) x K(B_2)`, the difference of the two induced maps. `BN` is the homotopy pushout of `BW_1 <- BE -> BW_2`, so `H(BN; K(F))` is the cofiber of the corresponding map for homology. The assembly maps are natural, so they give a map of cofiber sequences, and by (1) and the five lemma `pi_2(K') = H_2(BN; K(F))`.

**3. The homology term.** `K_j(F) = 0` for `j < 0`, `K_0(F) = Z`, `K_1(F) = F^x`, `K_2(F) = 0`. In the Atiyah--Hirzebruch spectral sequence `H_i(N; K_j(F)) => H_(i+j)(BN; K(F))` the terms of total degree 2 are `H_2(N;Z)`, `H_1(N; F^x) = 0`, since `N` is perfect, and `H_0(N; K_2(F)) = 0`. No differential goes into `H_2(N;Z)`, because it would come from a term with
`j < 0`. The differential from it goes to `H_0(N; K_1(F)) = K_1(F)`; it is zero, since this term is the contribution of the base point and splits off. So `H_2(BN; K(F)) = H_2(N;Z)`.

**4. The Nil term.** Let `D = A x A`, and let `T_D = D + S + S (x)_D S + ...` be the tensor algebra. By item 1 of `vogel-k-theory-of-pure-pushouts`, `pi_2(Omega^-1 Nil(D,S))` is isomorphic to the kernel of `K_2(T_D) -> K_2(D)`, that is, to `K_2(T_D, T_D^+)`, where `T_D^+` is the ideal of elements of positive degree. `T_D` has characteristic `p`, so it is a graded algebra over the field `F_p`, which lies in degree `0`. By `weibel-witt-modules-on-graded-k-theory` this group is a module over the ring `W(F_p)` of big Witt vectors, and every element is
annihilated by one of the ideals `I_m = 1 + t^m F_p[[t]]`. (The additive group of `W(F_p)` is the multiplicative group `1 + t F_p[[t]]`, and its unit is `1 - t`.) In this additive group, `p^j` times the unit is `(1 - t)^(p^j) = 1 - t^(p^j)`, which lies in `I_m` for `p^j >= m`. So every element of `K_2(T_D, T_D^+)` is annihilated by a power of `p`.

*The same without Witt vectors* (supplied by a referee). Let `B` be a ring with `pB = 0`. The homomorphism `T_D -> T_D[x]`, `a -> a x^i` for `a` of degree `i`, is split by `x -> 1`, and it maps the kernel of `K_2(T_D) -> K_2(D)` injectively to `NK_2(T_D) = ker(K_2(T_D[x]) -> K_2(T_D), x -> 0)`. So it is enough that `NK_2(B)` is `p`-primary torsion. It is the kernel of `K_1(Nil(B)) -> K_1(B)`, where `Nil(B)`
is the exact category of pairs `(Y, nu)` of a finitely generated projective module and a nilpotent endomorphism. For `q = p^k` consider the exact functor `(Y, nu) -> (Y[s]/(s^q - nu^q), s)` on `Nil(B)`. As `s^q - nu^q = (s - nu)^q`, the powers of `s - nu` give a filtration with `q` quotients `(Y, nu)`. By the additivity theorem the functor induces multiplication by `q`. On the
subcategory of the pairs with `nu^q = 0` it is `(Y[s]/s^q, s)`, which depends on `Y` only. Every element of `K_1(Nil(B))` comes from such a subcategory for some `q`, because `Nil(B)` is their directed union. If it also lies in the kernel of the map to `K_1(B)`, it is annihilated by `q`.

With (2) this proves the claim. `H_2(N;Z)` is finitely generated because `N` is finitely presented.
