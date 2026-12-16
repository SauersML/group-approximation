---
rg: 2
id: finitely-many-good-norms-can-hide-a-small-network
kind: claim
title: "Finitely many norms can be as good as one likes on large finite permutation models of a nonamenable group while another averaging operator has norm 1 on all of them; an example for Z/2 * Z/3 with the optimal norm for the three neighbours"
distinct_from:
  free-actions-of-free-products-strongly-converge: "That gives finite sets on which all norms are right in the limit. This shows that finitely many good norms do not imply this."
---

For an action of a group `G` on a finite set `X`, `|z|_X` is the norm of `z` in `C[G]` on the functions on `X` with sum 0, and `|z|_G` is the norm on `l^2(G)`. "Heard by finite permutations" means: there are finite `G`-sets `Y_n` with `|z|_{Y_n} -> |z|_G` for all `z`.

**Theorem 1 (a hidden colouring).** Let `M = Z/2 * Z/3` with generators `x` (order 2) and `y` (order 3), and let

    A = (x + y + y^2)/3,        B = (y + y^2 + xyx + x y^2 x)/4.

There are finite `M`-sets `X_j` with `|X_j| -> infinity`, on which `x` and `y` have no fixed points, such that `|A|_{X_j}` tends to `|A|_M = (1 + sqrt(13 + 8 sqrt 2))/6 = 0.98848...`, but `|B|_{X_j} = 1` for all `j`, while `|B|_M = (1 + 2 sqrt 2)/4 = 0.95710...`.

**Theorem 2 (finitely many norms are not enough).** Let `G` be a countable nonamenable group that is heard by finite permutations. For all `z_1, ..., z_k` in `C[G]` and each `eps > 0` there are finite `G`-sets `X_j` with `|X_j| -> infinity` and a finite set `S = S^(-1)` in `G` with the average `b` such that

- for each `i` the limit of `|z_i|_{X_j}` exists and lies between `|z_i|_G` and `|z_i|_G + eps`;
- `|b|_{X_j} = 1` for all `j`, but `|b|_G < 1`.

If `G` is a free product of finitely many nontrivial finite groups, one can choose the `X_j` such that each of these groups acts freely.

**Theorem 3 (the best possible value).** Let `G` be an infinite finitely generated group, and let `z = z*` in `C[G]` have coefficients that are not negative. Let `X_j` be finite `G`-sets with `|X_j| -> infinity`. Then `liminf |z|_{X_j} >= |z|_G`.

**Addition (symmetry).** Let `L` be a nonamenable free product of nontrivial finite groups `G_1, ..., G_m`, and let `K` be a finite group. Then `L x K` is heard by finite sets on which each `G_i` acts freely and `K` acts freely.

**Not covered.** In Theorem 2 the set `S` depends on `eps`. We do not know whether for each list `z_1, ..., z_k` one can have `|z_i|_{X_j} -> |z_i|_G` exactly, with one fixed `b` of norm 1. Theorem 1 does this for the list with the one element `A`.

**Known before.** Theorem 3 is the Alon-Boppana bound in a general form (for graphs with a common universal cover it is due to Y. Greenberg, as the survey below says); it is not new. Theorems 1 and 2 are easy consequences of known ideas. The good half is in R. van Handel's survey *The strong convergence phenomenon* (arXiv:2507.00346, Section 5.1.2) for the adjacency operator of random lifts of a finite graph: the eigenvalues of the base stay in every cover, and if they are good, the random lifts have the optimal spectral gap (consequence of Corollary 5.2 there, after C. Bordenave and B. Collins). The bad half is one line: averages over elements that act trivially on the base. We have not found the two halves put together as a statement about lists of norms (two short searches on 16 December 2026); experts may well know it.

**Status.** Proof in `finitely-many-good-norms-can-hide-a-small-network-proof`; for readers from outside in `notes/networks-from-finite-pieces.md`. Theorem 1 uses the theorem of C. Bordenave and B. Collins on random permutations (Annals of Mathematics 190, 2019). The last sentence of Theorem 2 and the addition rest on the preprint of M. Barbieri and U. Jezernik (arXiv:2602.11905), the addition also on the preprints named in `amenable-by-free-product-heard-by-permutations`; we did not check their proofs. One independent AI reader followed every step and found the proofs correct after small repairs ([review](../research-reviews/finitely-many-good-norms-can-hide-a-small-network-proof.md)). It also proposed the present proof of Theorem 1 and the two arguments for the addition; how they are written here was not read again. No human expert has checked it.
