---
rg: 2
id: free-products-of-amenable-groups-are-heard-proof
kind: route
title: "Finite quotients of the factors, random free actions of these, and the stability of strong convergence under reduced free products"
target: free-products-of-amenable-groups-are-heard
requires: [free-actions-of-free-products-strongly-converge]
---

Let `L` be the free product. We may leave out trivial factors.

**If `L` is amenable,** then it has only one factor or is `Z/2 * Z/2`. So it is amenable and residually finite. Let `X_n = L/N_n` for finite index normal subgroups `N_1 > N_2 > ...` with trivial intersection. Then `|z|_{X_n} -> |z|_L` for all `z`, if `L` is infinite: "at most" holds since `L` is amenable, and "at least" since for each finite subset `E` of `L` and all large `n` there are two points `x`, `y` of `X_n` such that `Ex` and `Ey` are disjoint copies of `E`, so that one can use differences of test functions with finite support. If `L` is finite, let `X_n` be two copies of `L`.

**Finitely many factors.** Let `L = G_1 * ... * G_m` be not amenable. Choose for each `i` finite index normal subgroups `N_i(1) >= N_i(2) >= ...` of `G_i` (they may be equal) with trivial intersection, and let `Q_i(n) = G_i/N_i(n)` and `L_n = Q_1(n) * ... * Q_m(n)`.

1. *Each factor converges.* For `z` in `C[G_i]` let `z_n` be its image in `C[Q_i(n)]`. Then `|z_n|_{Q_i(n)} <= |z|_{G_i}`, since `N_i(n)` is amenable. The canonical trace of `z_n` is equal to the one of `z` for large `n`, for each `z`. Used for the powers of `z*z` this gives `liminf |z_n|_{Q_i(n)} >= |z|_{G_i}`. So the images of the elements of `G_i` converge strongly, in moments and norms, to the elements of `G_i` in the reduced C*-algebra.
2. *The free product converges.* The reduced C*-algebra of a free product of groups is the reduced free product of those of the factors, with respect to the canonical traces. Strong convergence is stable under reduced free products (P. Skoufranis, arXiv:1202.5455; G. Pisier, arXiv:1203.3186). So `|z_n|_{L_n} -> |z|_L` for each `z` in `C[L]`.
3. *Finite sets.* For large `n` the groups `Q_i(n)` are not trivial and `L_n` is not `Z/2 * Z/2`, since `L` is not. By `free-actions-of-free-products-strongly-converge` there are finite `L_n`-sets on which the norms of all elements of `C[L_n]` are as near to those on `l^2(L_n)` as one likes, for finitely many elements at a time. Let `L` act through `L_n`. Take a countable set that is dense in `C[L]` for the `l^1` norm, and choose for each `n` such a set `X_n` that is good up to `1/n` for the first `n` elements. With 2 this gives `|z|_{X_n} -> |z|_L`.

**Countably many factors.** Let `L_(m)` be the free product of the first `m` factors. It is heard, by the two cases above. It is a quotient of `L`: send the other factors to 1. Choose for each `m` a finite `L_(m)`-set that is good up to `1/m` for the first `m` elements of a countable dense set in the union of the `C[L_(k)]`, as far as they lie in `C[L_(m)]`, and let `L` act on it. Each `z` in `C[L]` lies in `C[L_(k)]` for some `k`, and there `|z|_{L_(k)} = |z|_L`. QED
