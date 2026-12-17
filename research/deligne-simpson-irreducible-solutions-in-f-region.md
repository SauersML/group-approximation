---
rg: 2
id: deligne-simpson-irreducible-solutions-in-f-region
kind: claim
title: Diagonalizable conjugacy classes with determinants multiplying to 1 and small largest multiplicities contain an irreducible tuple with product 1 (Crawley-Boevey and Shaw)
---

Let `D_1, ..., D_q` be conjugacy classes of diagonalizable matrices in `GL_d(C)`. Let `mu_s` be the largest multiplicity of an eigenvalue of `D_s`. Suppose

- the product of the determinants of the classes is 1,
- `d - mu_s >= 2` for every `s`, and
- `(d - mu_1) + ... + (d - mu_q) > 2d`.

Then there are `A_s` in `D_s` with `A_1 A_2 ... A_q = 1` such that `C^d` has no proper nonzero subspace that is invariant under all `A_s`.

**Source.** This is a special case of two printed theorems, both read on 16 December 2026.

- W. Crawley-Boevey and P. Shaw, *Multiplicative preprojective algebras, middle convolution and the Deligne-Simpson problem*, Adv. Math. 201 (2006), [arXiv:math/0404186](https://arxiv.org/abs/math/0404186), Theorem 1.1. Let `alpha` be the dimension vector on the star-shaped graph with central entry `d` and with the entries `rank (A - xi_1)...(A - xi_j)` along the arm of `A in D_s`. If `alpha` is a positive root, if the product of the determinants is 1, and if `p(alpha) > p(beta) + p(gamma) + ...` for every nontrivial decomposition of `alpha` into positive roots that satisfy the corresponding determinant condition, then there is an irreducible solution.
- W. Crawley-Boevey, *Geometry of the moment map for representations of quivers*, Compositio Math. 126 (2001), Theorem 8.1 (read in the author's preprint), for `lambda = 0`. If `alpha` is in the fundamental region, then `p(alpha) > p(beta) + p(gamma) + ...` for all nontrivial decompositions into positive roots, except in three cases:
  - (I) the support is extended Dynkin and `alpha` is a multiple of the minimal imaginary root;
  - (II) one arrow joins two parts of the support, and `alpha` is 1 at both ends of this arrow;
  - (III) one arrow joins two parts of the support, `alpha` is 1 at its end `j`, and the part `K` at its other end is extended Dynkin, with `alpha` restricted to `K` a multiple of the minimal imaginary root.

**Why the hypotheses above are enough.** Order the eigenvalues of each class so that the multiplicities do not increase along the arm. The entries of `alpha` along an arm start with `d, d - mu_s`. They decrease strictly, and the steps are the multiplicities. So `(alpha, e_i) <= 0` at all vertices of the arms, and `(alpha, e_0) = 2d - sum (d - mu_s) < 0` at the centre. The support is connected. Hence `alpha` is in the fundamental region, and it is a positive root.

- In case (I) we would have `(alpha, e_0) = 0`.
- Case (II) needs two neighbouring entries 1. The arms decrease strictly and `d >= 2`, so there are none.
- In case (III), `K` contains the centre, because a piece of an arm is not extended Dynkin. So `j` is on an arm, with entry 1. It is not next to the centre, because `d - mu_s >= 2`. So `K` contains the centre and all its neighbours, and `(alpha, e_0) = 0`. This is excluded.
