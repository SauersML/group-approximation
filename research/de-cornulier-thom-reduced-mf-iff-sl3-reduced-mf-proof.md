---
rg: 2
id: de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf-proof
kind: route
title: Finite quotients twisted by small central characters make the unipotent radical visible, and the exact quotient supplies the norms
target: de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf
requires:
  - trace-mf-lifts-through-amenable-normal-subgroups
  - reduced-trace-mf-passes-to-free-product-with-z
  - mf-min-tensor-exact-mf-is-mf
  - commutative-ring-linear-groups-have-property-a
  - reduced-mf-kazhdan-subgroup-gate
---

Write `S_1 = SL_3(R)`, `S = S_1 x S_1`, `K = K_l`. Let `N` be the kernel of `K -> S`, `(B', B)` being the image of a matrix. `N` is
the image of a group of unipotent matrices, so it is nilpotent and amenable.

**The quotient.** `S` has trivial amenable radical. An amenable normal subgroup `M` of `S_1` is a linear group without
free subgroups of rank two, so by Tits' theorem it is virtually solvable. The identity component of its Zariski closure is a solvable group normalized by `S_1`,
which is Zariski dense in `SL_3`; so it is trivial. Thus `M` is finite and normal in a Zariski dense subgroup, so it is
centralized by a finite-index, still Zariski dense, subgroup of `S_1`, and hence consists of scalars `c` with `c^3 = 1` and `c` in `Z[1/l]`. So `c = 1`. An amenable normal
subgroup of `S` projects to such subgroups in both factors, so it is trivial. `S` and `S_1` are linear over a commutative
ring, so they have property A by `commutative-ring-linear-groups-have-property-a`, and property A of a countable group is equivalent to exactness of its
reduced C-star algebra (Higson and Roe, J. reine angew. Math. 519 (2000), 143--153, with Ozawa, C. R. Acad. Sci. Paris 330 (2000), 691--695).

**1 implies 3.** `C*_r(S) = C*_r(S_1) (x)_min C*_r(S_1)` is MF by `mf-min-tensor-exact-mf-is-mf`. By part (a) of
`trace-mf-lifts-through-amenable-normal-subgroups`, `S` is reduced trace-MF. For part (b) with `E = K` we need the maps `rho_i`.

*Construction.* Let `p != l` be a prime, `G_p = K_0(Z/p)`, and let `r_p : K_0(R) -> G_p` be reduction mod `p`. The centre of `G_p`
contains `{z(t) : t in Z/p}`. For an integer `a` let `V_(p,a)` be the subspace of `l^2(G_p)` on which `z(t)` acts, under the left regular representation, by
`exp(2 pi i a t / p)`. It is invariant, and the normalized trace on it of `g` in `G_p` is `exp(2 pi i a t/p)` if `g = z(t)`, and `0` if `g` is not
of this form: the projection onto it is `(1/p) sum_t exp(-2 pi i a t/p) z(t)`, and the regular trace is `delta_1`.

Let `A_p = l^(k_p)` be the largest power of `l` with `A_p^2 <= p`. So `k_p -> infinity` and `A_p / p -> 0`. Let `pi_p` be the representation of `K_0(R)` on the
direct sum of the `V_(p,a)` with `0 <= a < A_p`, which all have the same dimension. It has three properties.

* `||pi_p(z(1)) - 1|| = max_(0 <= a < A_p) |exp(2 pi i a/p) - 1| -> 0`. So `||pi_p(z(m)) - 1|| -> 0` for each integer `m`.
* Let `g` in `K_0(R)` not be of the form `z(t)`. Then some entry of `g - I` outside the corner is a nonzero element of `R`, and it
  stays nonzero mod `p` for all but finitely many `p`. So `tr pi_p(g) = 0` for large `p`.
* Let `t` in `R` not be an integer: `t = c/l^k` with `k >= 1` and `l` not dividing `c`. Then `t` mod `p` is the class of the integer
  `s = (c + p u)/l^k`, where `u` is an integer with `p u = -c` mod `l^k`; `l` does not divide `u`. So
  `exp(2 pi i a s/p) = exp(2 pi i a u/l^k) exp(2 pi i a c/(l^k p))`. For fixed `t` we may take `0 <= u < l^k`. The second factor tends to `1` uniformly in `0 <= a < A_p`. The first factor is the `a`-th
  power of a nontrivial `l^k`-th root of unity, and once `k_p >= k` its sum over `0 <= a < A_p` is `0`. So
  `tr pi_p(z(t)) -> 0`.

Choose a set-theoretic section `f : K -> K_0(R)` with `f(1) = 1` and put `rho_p = pi_p o f`. As `f(g) f(h)` and `f(gh)` differ by some `z(m)` with `m` an integer, the first
property gives `||rho_p(g) rho_p(h) - rho_p(gh)|| -> 0`. If `g != 1` in `K` then `f(g)` is not in `z(Z)`, and the other two
properties give `tr rho_p(g) -> 0`. So part (b) applies and `K` is reduced trace-MF.

**3 implies 4.** `K` is infinite, so this is `reduced-trace-mf-passes-to-free-product-with-z`.

**4 implies 2.** `K` is a subgroup of `K * Z`; MF of the reduced algebra passes to subgroups (`reduced-mf-kazhdan-subgroup-gate`, part 1).

**2 implies 1.** The matrices `diag(1, B', I_3, 1)` form a copy of `S_1` in `K_0(R)` that meets `z(Z)` trivially. So `S_1` embeds in `K`, and the same
subgroup permanence applies. QED
