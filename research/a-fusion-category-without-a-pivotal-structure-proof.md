---
rg: 2
id: a-fusion-category-without-a-pivotal-structure-proof
kind: route
title: "A centre with one pivotal structure and central charge -1 (after Lin, Wang and Zheng)"
target: a-fusion-category-without-a-pivotal-structure
requires: []
---

**Source.** This is the proof of Theorem 2.1 in H. Lin, Y. Wang and H. Zheng, [arXiv:2612.20813](https://arxiv.org/abs/2612.20813), told in our words; the first counterexample and the uniqueness argument are from H. Lin and H. Zheng, [arXiv:2612.20629](https://arxiv.org/abs/2612.20629). The idea and the construction are theirs. Only the second reason in step 4 and the numerical check are ours.

Quoted results: [DMNO] is A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion categories*, arXiv:1009.2117. [DGNO] is V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*, arXiv:0906.0620.

**Notation.** `z = exp(2 pi i/16)`. `W(g,k)` is the modular category of the affine Lie algebra of `g` at level `k`, with its positive spherical structure. For a nondegenerate braided fusion category `D` with a spherical structure, `xi(D)` is the sum of `d(X)^2 theta(X)` over the simple objects, divided by the positive square root of `dim(D)`. For `W(g,k)` it is `exp(2 pi i c/8)`, with `c` the central charge.

## 1. The test

**If `C` has a pivotal structure and its centre `Z(C)` has no nontrivial invertible object, then `Z(C)` has a spherical structure with `xi = 1`.**

The quotients `s(X)` of left and right dimension of the simple objects form a tensor automorphism of the identity functor of `C`. So `(1, s)` is an invertible object of `Z(C)`. It is trivial by assumption, hence `s = 1` and `C` is spherical. Its spherical structure induces one on `Z(C)`. By Müger's theorem on the centre of a spherical category, the sum of `d(X)^2 theta(X)` over the simple objects of `Z(C)` is `dim(C)`, and `dim Z(C) = dim(C)^2` with `dim(C) > 0`. Hence `xi = 1`.

## 2. The building block

Let `B = W(sp_6, 4)`. Its central charge is `4*21/8 = 21/2`. It has 35 simple objects, labelled by the partitions `4 >= a >= b >= c >= 0`. The only nontrivial invertible one is `J = X_444`; it has dimension 1 and conformal weight 3. So `T = 1 + J` is the regular algebra of a Tannakian subcategory. Let `E` be the category of local `T`-modules in `B`. It is nondegenerate, `dim(E) = dim(B)/4` and `xi(E) = xi(B) = z^(21) = z^5`.

**`E` has no nontrivial invertible object.** The underlying object of an invertible one has Frobenius-Perron dimension 2. If it is not `1 + J`, it is a simple object `X` of dimension 2 with `J X = X`. The simple objects fixed by `J` are `X_222`, `X_420` and `X_321`, with dimensions about 10.05, 24.27 and 37.16. (The papers exclude this case without numbers.)

## 3. The centre

Let `g` be an automorphism of the field of complex numbers with `g(z) = z^3`. Write `E^g` for the conjugate category and `E^rev` for `E` with the reversed braiding. Put

`D = E^g x E^g x E^g x E^rev` (Deligne products).

**`D` has at most one pivotal structure.** By step 2, `D` has no nontrivial invertible objects. In a nondegenerate category the tensor automorphisms of the identity functor correspond to the invertible objects [DGNO, Lemma 3.31]. So there is only the trivial one, and two pivotal structures differ by such an automorphism. The one pivotal structure is the product of those transported from `E`; it is spherical.

**`D` is the centre of a fusion category.** By [DMNO, Proposition 5.8] this means that the class of `D` in the Witt group is trivial. Let `I_n = W(so_n, 1)`. Conformal embeddings and passing to local modules keep the Witt class. The embeddings `sp_6` at level 4 into `so_21` at level 1 (adjoint representation) and `so_7 + so_7 + so_7` at level 1 into `so_21` at level 1 (blocks) give

`[E] = [B] = [I_21] = 3 [I_7]`.

`I_21` and `I_7` are Ising categories. With positive dimensions the spin object has twist `z^21 = z^5` in the first and `z^7` in the second. In the conjugate `(I_21)^g` the spin object has dimension `g(z^2 + z^(-2)) = -sqrt(2)` and twist `z^15`. An Ising category has a second spherical structure, which changes the sign of the spin object. With it the dimension is `sqrt(2)` and the twist `-z^15 = z^7`. An Ising braided category is determined by this twist [DGNO, Appendix B], so `(I_21)^g = I_7` as braided categories. Conjugation respects Witt equivalence. Hence `[E^g] = [I_7]`, and

`[D] = 3 [E^g] - [E] = 3 [I_7] - 3 [I_7] = 0`.

So there is a fusion category `C` with `Z(C) = D` as braided categories.

## 4. The central charge of `D` is -1

The Gauss sum of `E` is the positive root of `dim(E)` times `z^5`. Conjugation gives `g(sqrt(dim E)) z^15`. So `xi(E^g) = z^15`, provided that `g(sqrt(dim E))` is positive.

**It is positive.** The authors quote S.-H. Ng, E. Rowell, Y. Wang and Q. Zhang, *Higher central charges and Witt groups*, Theorem 3.5. A second reason: let `K` be the algebra in `B` of the embedding into `so_21`, and `B_K` the fusion category of its modules. By [DMNO, Corollary 3.30], `Z(B_K) = B x (I_21)^rev`. So `dim(B_K) = sqrt(dim B) sqrt(dim I_21) = 2 sqrt(dim B) = 4 sqrt(dim E)`. The global dimension of a fusion category is positive, and so is the one of its conjugate. Hence `g(sqrt(dim E)) > 0`.

On the Ising category we could pass to the other spherical structure. On `E^g` we cannot, because it has only one. This is the whole point. Therefore

`xi(D) = (z^15)^3 z^(-5) = z^40 = -1`.

## 5. The end

Suppose `C` had a pivotal structure. By step 1, `D = Z(C)` would have a spherical structure with `xi = 1`. By step 3 it is the only pivotal structure of `D`, and by step 4 it has `xi = -1`. This is a contradiction. So `C` has no pivotal structure.

## Numerical check

`experiments/fusion-category-without-pivot/check.py` computes dimensions and twists of `B` from the Weyl formula. It finds the 35 simple objects, the two invertible ones, the three dimensions in step 2, `xi(E) = z^5`, and `xi = z^15` after conjugation (for both extensions of `g` to the 32nd roots of unity).
