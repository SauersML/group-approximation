---
rg: 2
id: vanishing-homology-all-covers-positive-l2-proof
kind: route
title: Attach m trivial cells and then m cells along a matrix that is the identity modulo p and has an l^2 kernel
target: vanishing-homology-in-all-covers-positive-l2-betti
requires:
  - integral-matrices-can-have-eigenvalue-one-over-p
  - direct-finiteness-fails-in-every-positive-char
---

**A finitely presented group.** By the second premise there is a finitely presented group `H` for which `F_p[H]` is not directly finite. The group `G = C_l wr H`, with a prime `l != p`, is finitely generated and recursively presented. By item 1 of the first premise there is a self-adjoint `N` in `M_2(Z[G])` with `dim_G ker(N - 1/p) > 0`. By Higman's embedding theorem `G` lies in a finitely presented group `pi`. The space `l^2(pi)` is an orthogonal sum of copies of `l^2(G)` as a representation of `G`, and von Neumann dimension is preserved by induction, so `M = I - pN` in `M_2(Z[pi])` has a kernel on `l^2(pi)^2` of the same positive dimension.

**The complex.** Let `K` be a finite 2-dimensional CW complex with fundamental group `pi`. Put `r = n - 1 >= 2` and let `K_1` be the wedge of `K` with two spheres `S^r`. In the universal covering of `K_1` the lifts of the two spheres give classes in `pi_r(K_1)` that generate a free `Z[pi]`-submodule of rank 2 which maps isomorphically onto the summand `Z[pi]^2` of the cellular chain group `C_r` given by the two new cells. Attach two `n`-cells along the elements of this submodule given by the two rows of `M`. The result `Y` is finite of dimension `n`, and `pi_1(Y) = pi`, because `n >= 3`.

**Its homology in degree `n`.** The cells of dimension `n` are the two new ones, because `n > 2`. So the cellular chain complex of the universal covering, in degrees `n` and `n - 1`, is

    0 -> Z[pi]^2 --M--> Z[pi]^2 ⊕ C_(n-1)(K~),

with image in the first summand; here left modules are used and `M` acts on rows by multiplication from the right.

- *Coefficients `F_p`.* For the connected covering `Y'` that belongs to a subgroup `L` of `pi`, `H_n(Y'; F_p)` is the kernel of `M` on `F_p[L\pi]^2`. As `M = I` modulo `p`, it is `0`.
- *Coefficients `Q`.* `H_n(Y'; Q)` is the kernel of `M = I - pN` on `Q[L\pi]^2`. Let `x` be in the kernel. After multiplication by an integer its coordinates are integers, finitely many of them nonzero. From `x = xpN` it follows that all of them are divisible by `p`, and then by every power of `p`. So `x = 0`.
- *`L^2`.* `b_n^(2)` is the von Neumann dimension of the kernel of `M` on `l^2(pi)^2`, acting on rows from the right. The map `xi -> xi^*` turns rows into columns and multiplication by `M` from the right into multiplication by `M^* = M` from the left. So this dimension is the positive number above. ∎
