---
rg: 2
id: induced-random-complexes-obey-frobenius-reciprocity-proof
kind: route
title: "Compute the trace on the one copy that contains the root; only elements of H can bring a simplex back"
target: induced-random-complexes-obey-frobenius-reciprocity
requires: []
---

Notation is as in the claim. `C_n(K)` is the Hilbert space of square-summable oriented `n`-chains of `K`, and `L_K` is the Laplacian on it. `P_K` is the orthogonal projection onto its kernel, the harmonic chains. For an irreducible representation `theta` of `H` let

    e_theta = (dim theta / |H|) * sum over h in H of conj(chi_theta(h)) h ,

the projection onto the `theta`-isotypic part of any unitary representation of `H`; in the same way `e_rho` for `G`.

**The formula for the dimension.** By the definition of the trace in the paper (Section 4), for a field `T = (T_[K,o])` of bounded operators on `C_n(K)` that is compatible with isomorphisms of `H`-complexes,

    tr_mu(T) = E [ (1/|o|) * sum over x in o of  sum over n-simplices s containing x of  <T s, s> / (n+1) ],      (1)

where `E` is the mean over `[K,o]` with law `mu`. The orientation of `s` does not matter. The operators `L_K`, `P_K` and `e_theta` act in each fibre: the kernel of a decomposable operator is the field of the kernels. So

    m_n(theta, mu) = (1/dim theta) tr_mu(e_theta P_K).                                      (2)

The number (1) does not use that `mu` is a limit of finite complexes.

**The copies.** Let `K' = G x_H K`. For a coset `c = gH` let `K_c` be the full subcomplex on the vertices `[g', x]` with `g'` in `c`. Then `K'` is the disjoint union of the `K_c`, there is no simplex between different copies, `g K_c = K_(gc)`, and `x -> [1,x]` is an isomorphism of `H`-complexes from `K` to `K_H`, since `h[1,x] = [h,x] = [1,hx]`. So `C_n(K')` is the orthogonal sum of the `C_n(K_c)`, the Laplacian respects this sum, and so does `P_(K')`. On `C_n(K_H)`, identified with `C_n(K)`, it is `P_K`.

**The computation.** Let `s` be an `n`-simplex of `K` and `s'` its image in `K_H`. Then `P_(K') s'` is `P_K s`, seen in `C_n(K_H)`. For `g` in `G` outside `H` the chain `g P_(K') s'` lies in `C_n(K_(gH))`, which is orthogonal to `s'`. So

    <e_rho P_(K') s', s'> = (dim rho / |G|) * sum over h in H of conj(chi_rho(h)) <h P_K s, s>.

The restriction of `chi_rho` to `H` is the sum of the `m(theta, rho|H) chi_theta`. Hence

    <e_rho P_(K') s', s'> = dim rho * (|H|/|G|) * sum over theta of  (m(theta, rho|H) / dim theta) <e_theta P_K s, s>.     (3)

**The root.** The root orbit of `K'` is `o' = G[1,o]`. The projection `P_(K')` commutes with `G` and `e_rho` is central, so `<e_rho P_(K') t, t>` does not change when `t` is replaced by `gt`. So the sum over the simplices that contain a vertex `x'` has the same value for all `x'` in one `G`-orbit, in particular for all `x'` in `o'`. The mean over `o'` in (1) is therefore equal to the mean over the vertices `[1,x]`, `x` in `o`. The simplices of `K'` that contain `[1,x]` are the images `s'` of the simplices `s` of `K` that contain `x`. So (1) for `ind(mu)` and (3) give

    tr_(ind(mu))(e_rho P_(K')) = dim rho * (|H|/|G|) * sum over theta of (m(theta, rho|H) / dim theta) tr_mu(e_theta P_K).

Divide by `dim rho` and use (2) on both sides. For `H = 1` the only `theta` is trivial, `m(theta, rho|H) = dim rho`, and `m_n(theta, mu) = b_n(mu)`. QED

**A check.** Let `K` be one point, `H = 1`, `G` of order 2. Then `K'` is two points exchanged by `G`. For the trivial `rho` and `n = 0` the multiplicity in the homology is 1, and there are 2 vertices, so `m_0 = 1/2 = (dim rho/|G|) * 1`.

**What replaces the finite models.** The proof for sofic complexes reads the formula off finite complexes, where it is Frobenius reciprocity, and passes to the limit by the approximation theorem for `l^2`-multiplicities, which needs soficity. Here (3) is Frobenius reciprocity at a single simplex, before any mean is taken.
