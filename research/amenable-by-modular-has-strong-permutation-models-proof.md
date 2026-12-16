---
rg: 2
id: amenable-by-modular-has-strong-permutation-models-proof
kind: route
title: "Build on finite PSL_2(Z)-sets with the right norms and free stabilizers (Shen and Wu); over a free group the extension splits"
target: amenable-by-modular-has-strong-permutation-models
requires: [free-times-finite-has-strong-permutation-models]
---

Notation: `|z|_V` is the norm of the group ring element `z` on the representation `V`; `l^2_0(X)` are the functions with sum 0. "Heard" means PPermF. Quoted: (a) Y. Shen and Y. Wu, arXiv:2511.02517v3, Theorem 4.8: for random permutations of `6n` points of orders 2 and 3 without fixed points, uniform and independent, for each self-adjoint `z` in `C[PSL_2(Z)]` and `eps > 0`, `|z| <= (1 + eps) |z|_{l^2(M)}` on `l^2_0` with probability tending to 1. (b) Strong convergence passes to matrix coefficients of a fixed size (M. Magee, arXiv:2503.21619, Proposition 3.3). (c) `free-times-finite-has-strong-permutation-models`, parts 2 and 3.

**Lemma.** Let `H` be a subgroup of finite index `m` in a countable group `G`, and let `H` be heard, by the finite sets `W_j`. Let `X_j = G x_H W_j`. Then for each `z` in `C[G]` the norms `|z|_{l^2_0(X_j)}` tend to `max(|z|_{l^2_0(G/H)}, |z|_{l^2(G)})`.

*Proof.* `l^2_0(X_j)` is the orthogonal sum of two invariant subspaces: `l^2_0(G/H)`, the functions that are constant on the fibers of `X_j -> G/H`, and `E_j`, the functions with sum 0 on each fiber, which is induced from `l^2_0(W_j)`. On `E_j` the element `z` acts as a fixed `m x m` matrix over `C[H]`. By (b) its norm tends to the norm of this matrix on `l^2(H)^m`, that is, to `|z|_{l^2(G)}`. QED

*Proof of the theorem, part 1.*

1. By (a), used for `z*z`, there are finite `M`-sets `Y_n` on which the generators `x`, `y` of orders 2 and 3 have no fixed points, with `limsup |z|_{l^2_0(Y_n)} <= |z|_{l^2(M)}` for all `z` in `C[M]`. (Take `Y_n` good up to `1/n` for the first `n` elements of a countable set that is dense in `C[M]` for the `l^1` norm.)
2. The average of `1, x, y, y^(-1)` has norm less than 1 on `l^2(M)` (Kesten), so `M` is transitive on `Y_n` for large `n`. Let `Y_n = M/H_n`. By Kurosh's theorem a subgroup of `M` that is not free contains a conjugate of `x`, `y` or `y^(-1)`. These have no fixed points, so `H_n` is free. It has finite index in the nonamenable group `M`, so its rank is finite and at least 2.
3. Let `G_n` be the preimage of `H_n` in `G`. The extension of `H_n` by `N` splits, so `G_n = N x| H_n`. By (c), part 2, `G_n` is heard.
4. For `z` in `C[G]` with image `z'` in `C[M]`: `|z|_{l^2_0(G/G_n)} = |z'|_{l^2_0(Y_n)}`, and by step 1 the limsup is at most `|z'|_{l^2(M)}`. This is at most `|z|_{l^2(G)}`, as `N` is amenable. By the lemma for `G_n` in `G` there are finite `G`-sets with norms near `max(|z|_{l^2_0(G/G_n)}, |z|_{l^2(G)})`, and this tends to `|z|_{l^2(G)}`.
5. Choose for each `n` one of these sets that is good up to `1/n` for the first `n` elements of a countable set that is dense in `C[G]` for the `l^1` norm.

*Part 2.* Let `G = A wr M`, `N` the sum of copies of `A` over `M`, and `m` the index of `H_n`. As an `H_n`-set `M` is free with `m` orbits, so the preimage of `H_n` is `A^m wr H_n`. In step 3 use (c), part 3. `N` is amenable, so step 4 is unchanged.

*Part 3.* Let `L` be a finitely generated nonamenable subgroup of `M`. Restrict the sets `Y_n` to `L`. For `z` in `C[L]` the norms on `l^2(L)` and `l^2(M)` are equal, so step 1 holds for `L`. In step 2 use the average of 1, finitely many generators of `L` and their inverses. The stabilizers in `L` are the groups `H_n` intersected with `L`, so they are free, of finite index in `L`, and of finite rank at least 2. The rest is unchanged; for `A wr L` use that `L` is a free set for its subgroups. *Which groups are these?* By Kurosh's theorem `L` is a free product of finitely many copies of `Z`, `Z/2` and `Z/3`. Each such product is a subgroup of `M`: take a finite tree with at least one inner vertex, in which each inner vertex has three edges in a cyclic order, and divide its ends in any way into two kinds. It gives a transitive finite `M`-set: the points are the pairs of an inner vertex and an edge at it, and one point for each end of the first kind; `y` turns around the inner vertices and fixes the ends of the first kind, and `x` exchanges the two sides of an edge, or has a fixed point at an end of the second kind. The stabilizer is the free product of one `Z/3` for each end of the first kind and one `Z/2` for each end of the second kind. The numbers of ends can be made as large as one likes, one may leave out factors, and `Z` is a subgroup of `Z/2 * Z/2`. QED
