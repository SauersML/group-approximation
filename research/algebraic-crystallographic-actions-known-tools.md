---
rg: 2
id: algebraic-crystallographic-actions-known-tools
kind: claim
title: Known tools for proper cocompact actions on homogeneous spaces of unipotent type
---
**Setting (S).** `G` is a real algebraic group and `H` an algebraic subgroup that contains a maximal reductive subgroup of `G`. `Γ` is a subgroup of `G` that acts properly discontinuously on `X = G/H` by left translations, with compact quotient. (Example: `G = Aff(R^n)`, `H = GL_n(R)`, `X = R^n`.) `R(G)` is the radical and `R_u(G)` the unipotent radical. "Dense" means Zariski dense.

**Statement.**

1. Let a real algebraic group `G` act algebraically on a variety `X` isomorphic to `R^m`, let a maximal reductive subgroup of `G` fix a point of `X`, and let a subgroup `Γ` of `G` act properly discontinuously and with compact quotient on `X`. Then `R_u(G)` acts transitively on `X`, so that `X = G/H` is as in (S). If `Γ` is torsion-free, then `cd Γ = dim X = m`.

In parts 2–5 we are in setting (S), `Γ` is dense in `G`, and `G` is Zariski connected.

2. Put `Δ = Γ ∩ R(G)`, and let `Δ~` be its Zariski closure. (It is normal in `G`; we write `G/Δ~` for the algebraic group that contains this quotient with finite index.) Then `Γ/Δ` acts properly discontinuously and with compact quotient on `X_1 = Δ~\X`, which is again a space as in (S), for the group `G/Δ~`, and `(Γ/Δ) ∩ R(G/Δ~) = 1`. Moreover `dim X_1 = dim X - h(Δ)`, where `h` is the Hirsch length.
3. If `Γ ∩ R(G) = 1` and `Γ` is torsion-free, then the projection of `Γ` to `G/R(G)` is injective with discrete image. So `dim X <= dim L/K` for a Levi subgroup `L` of `G` with maximal compact subgroup `K`.
4. Let `S` be a maximal reductive subgroup of `G` with fixed point `p in X`. There is an `S`-equivariant isomorphism of varieties between `X` and `T_pX`, given by the exponential map of `R_u(G)` on a suitable `S`-invariant complement of the Lie algebra of the stabilizer of `p`. If `S` acts effectively on `X`, it acts faithfully on `T_pX`. If `Γ` acts freely on `X`, every element of `S` has the eigenvalue `1` on `T_pX`.
5. If the action of `S` on `T_pX` is irreducible, then `X` can be identified with a vector space in such a way that `G` acts by affine maps.

Further:

6. A Zariski dense subgroup of `SL_d(R)`, `d >= 2`, or `Sp_4(R)` contains `R`-regular elements, and these are Zariski dense. Their eigenvalues are real with different absolute values.
7. No subgroup of `Aff(R^5)` with linear part contained and dense in `SO(3,2)` acts properly discontinuously on `R^5`.
8. If `Λ` is a cocompact lattice in a connected simple Lie group of real rank at least `2` with finite centre, then `H^1(Λ, E) = 0` for every finite-dimensional real representation `E` of `Λ`.

**Sources.** 1–5: G. Tomanov, *Properly discontinuous group actions on affine homogeneous spaces*, Proc. Steklov Inst. Math. 292 (2016), 260–271, https://arxiv.org/abs/1507.08179, Propositions 2.1, 2.3, 2.4, 2.6 and Corollary 2.7; K. Dekimpe and N. Petrosyan, *Crystallographic actions on contractible algebraic manifolds*, Trans. Amer. Math. Soc. 367 (2015), 2765–2786, https://arxiv.org/abs/1007.2749, Lemmas 2.3, 2.5, 2.7, 2.9, 2.10, 2.12 and 2.14. 6: Theorem 4.1 of Tomanov's paper, where Benoist–Labourie, Prasad, and Abels–Margulis–Soifer are cited. 7: Abels, Margulis and Soifer, J. Differential Geom. 60 (2002), 315–344, Theorems A and B, quoted as Theorem 4.2(a) in Tomanov's paper. 8: Margulis; quoted as Theorem 2.3 in the survey https://arxiv.org/abs/2003.02956.
