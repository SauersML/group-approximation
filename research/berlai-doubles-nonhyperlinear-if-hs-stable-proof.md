---
rg: 2
id: berlai-doubles-nonhyperlinear-if-hs-stable-proof
kind: route
title: Finite-dimensional unitary representations of SL_d(Z) and Sp(2g,Z) are congruence representations, so F_r has a uniform gap in them and its invariant vectors are fixed by b^16
target: berlai-doubles-nonhyperlinear-if-sln-z-flexibly-hs-stable
requires: []
---
Notation as in `berlai-doubles-over-free-groups-are-nonsofic-proof`: `H = F_r` in the upper left block `SL_2(Z)` of `SL_n(Z[1/p])`, `S` its finite symmetric generating set, `m = b^16`. Steps 1 to 3 there use no stability, and what follows from them is about `SL_2(Z)` only:
- (a) `m` is not in `H`;
- (b) there is `kappa > 0` such that for every `q >= 1` and every unitary representation of the image `H_q` of `H` in `SL_2(Z/q)`, the distance from a vector `v` to the invariant vectors is at most `(1/kappa) max over s in S of ||s v - v||`;
- (c) for every `q >= 1` there is `h in H` with `m = h mod q`.

For item 1 let `Q = SL_d(Z)`, `3 <= d <= n`, embedded as the upper left block. It contains the block `SL_2(Z)`, hence `H` and `m`. Item 2 is step 5.

**1. Representations of Q.** Let `pi` be a finite-dimensional unitary representation of `Q`. The elementary matrix `z = e_13(1)` is the commutator of `e_12(1)` and `e_23(1)` and commutes with both. On each eigenspace of `pi(z)`, with eigenvalue `c` and dimension `e`, the determinant of the commutator gives `c^e = 1`. So `pi(z)` has finite order `N`. All elementary matrices
`e_ij(1)` are conjugate in `Q` to `z` or its inverse, so `pi` is trivial on the normal closure of the `e_ij(N)`. For `d >= 3` this is the principal congruence subgroup `Q(N)` (Bass-Lazard-Serre, Mennicke). So `pi` factors through `SL_d(Z/N)`, and `H` acts through `H_N`. By (b) the restriction of `pi` to `H` has the gap `kappa`, and by (c) every `H`-invariant vector is `m`-invariant.

**2. Reduction.** `G_r` and `Gamma_r` contain `P = Q *_H Q`, because `Q` lies in `SL_n(Z[1/p])`, as in step 2 of `gap-subgroup-nonsofic-double-over-stable-group-proof`. Hyperlinearity passes to subgroups. Let `i_0, i_1 : Q -> P` be the two embeddings and `w = i_0(m) i_1(m)^(-1)`. By (a), `w != 1`.

**3. Correction.** Suppose `P` is hyperlinear and `Q` is flexibly Hilbert-Schmidt stable. Then there are asymptotic homomorphisms `u_k : P -> U(d_k)` with normalized trace of `u_k(g)` tending to 0 for every `g != 1`. Apply stability to `u_k i_0` and `u_k i_1`. In each case the last `D_k - d_k` rows of `rho_k(g)` are unit vectors
and those of `u_k(i_j(g)) + 0` are 0, so `(D_k - d_k)/D_k -> 0`. So the zero matrix in the direct sum may be replaced by the identity. After adding trivial representations both corrections `rho_0, rho_1` (index `k` omitted) act on the same `C^D`, `D/d_k -> 1`, and for `j = 0, 1` and every `g in Q` the normalized Hilbert-Schmidt norm of
`(u_k(i_j(g)) + 1) - rho_j(g)` tends to 0, where `+ 1` is the direct sum with the identity on `C^(D - d_k)`.

**4. The gap.** Let `Q` act on the `D x D` matrices with the normalized Hilbert-Schmidt norm by `g.X = rho_0(g) X rho_1(g)^*`. This is a finite-dimensional unitary representation, and `||g.1 - 1||_2 = ||rho_0(g) - rho_1(g)||_2`. For `s in S`, `i_0(s) = i_1(s)`, so this tends to 0. By step 1 there are `H`-invariant matrices `X` with `||X - 1||_2 -> 0`, and `m.X = X`. Hence
`||rho_0(m) - rho_1(m)||_2 <= 2 ||X - 1||_2 -> 0`, so `||u_k(w) - 1||_2 -> 0` and the normalized trace of `u_k(w)` tends to 1. This contradicts `w != 1`.

**5. The symplectic case.** Let `3 <= g`, `2g <= n`, and let `Q = Sp(2g,Z)` be the group of integer matrices that preserve the form on `Z^(2g)` with hyperbolic pairs `(e_1,e_2), (e_3,e_4), ...`. It lies in the upper left block `SL_(2g)(Z)` and contains the block `SL_2(Z)` on `e_1, e_2`, hence `H` and `m`.
Only step 1 has to be replaced. Let `pi` be a finite-dimensional unitary representation of `Q`, and write `x_c(t)` for the root elements, with roots `+-c_i +- c_j` (short) and `+-2c_i` (long).
- `x_(c_1-c_3)(1)` is, up to sign of the parameter, the commutator of `x_(c_1-c_2)(1)` and `x_(c_2-c_3)(1)` and commutes with both. By the determinant argument its image has finite order.
- `x_(2c_1)(2)` is, up to sign, the commutator of `x_(c_1-c_2)(1)` and `x_(c_1+c_2)(1)` and commutes with both. So its image has finite order, and so has that of `x_(2c_1)(1)`.
- The Weyl group is realized in `Q` and is transitive on the roots of each length. So there is `N` such that `pi` is trivial on all `x_c(N)`, hence on their normal closure, which is the principal congruence subgroup of level `N` (Bass-Milnor-Serre).

So `pi` factors through `Sp(2g,Z/N)`, and `H` acts through its image in the block `SL_2(Z/N)`, which is `H_N`. By (b) and (c) the conclusion of step 1 holds. Steps 2 to 4 are unchanged. QED
