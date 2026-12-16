---
rg: 2
id: op-hadwiger-reflection-groups-proof
kind: route
title: The classification reduces every irreducible type to simplex, demicube, unconditional or planar symmetry, and E6 to a finite certificate
target: op-hadwiger-reflection-groups
requires: [op-hadwiger-simplex-symmetry, op-hadwiger-demicube-symmetry, op-hadwiger-unconditional-dims-3-4, op-hadwiger-planar-levi, op-illumination-equals-covering]
artifacts: [research/artifacts/op-convex/e6_illumination_certificate.py, research/artifacts/op-convex/e6_check_independent.py]
---
**Parallelotopes.** A parallelotope in `R^d` has illumination number `2^d`: it is an affine image of `[-1,1]^d`; a direction `u` illuminates the vertex `v` iff `u_iv_i < 0` for all `i`, so distinct vertices need distinct directions, and the `2^d` directions `-v` suffice (a boundary point is illuminated by `-v` for any vertex `v` of the smallest face containing it). It remains to show `I(K) <= 2^d - 1` when `K` is not a parallelotope.

**Classification** (Coxeter; see J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Chapter 2). Up to an isometry of `R^d`, `W` is the reflection group of a root system of type `A_d (d>=2)`, `B_d (d>=2)`, `D_d (d>=4)`, `E_6, E_7, E_8, F_4, H_3, H_4` or `I_2(m) (m>=3)`; the types `C_d` and `G_2` give the same groups as `B_d` and `I_2(6)`. If `W' ⊆ W` acts on the same `R^d`, and every `W'`-invariant convex body that is not a parallelotope has illumination number at most `2^d - 1`, then the same holds for the `W`-invariant ones.

* `d = 2`: [[op-hadwiger-planar-levi]].
* `A_d`, `d >= 3`: `W = S_{d+1}` acting on `{v in R^{d+1} : Σv_i = 0}` by permuting coordinates; [[op-hadwiger-simplex-symmetry]].
* `D_d`, `d >= 5`: [[op-hadwiger-demicube-symmetry]]. `B_d`, `d >= 5`, contains `D_d`.
* `B_3`, `B_4`, `D_4`, `F_4`, `H_3`, `H_4`: here `W` contains the reflections in `d` mutually orthogonal hyperplanes, so in a suitable orthonormal basis `K` is 1-unconditional, and [[op-hadwiger-unconditional-dims-3-4]] gives `I(K) <= 2^d - 2`. Orthogonal roots: `e_1,...,e_d` for `B_d` and `F_4`; `e_1±e_2, e_3±e_4` for `D_4`; `H_3` is the symmetry group of a regular icosahedron, which has three mutually perpendicular planes of symmetry; the 120 roots of `H_4` (unit icosians) include `±e_1, ±e_2, ±e_3, ±e_4`.
* `E_8` contains the roots `±e_i±e_j` (`1 <= i < j <= 8`), so `W` contains the group of type `D_8`; [[op-hadwiger-demicube-symmetry]].
* `E_7` can be realised in `{v in R^8 : Σv_i = 0}` with roots `e_i-e_j` and the vectors with four coordinates `1/2` and four `-1/2`. So `W` contains `S_8` acting by permutations; [[op-hadwiger-simplex-symmetry]] with `d = 7`.
* `E_6`: below, `I(K) <= 54 < 2^6 - 1`.

**Type `E_6`.** The centroid of `K` is `W`-invariant, hence `0`, and `0 in int K`. For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. As usual `u` illuminates `x` iff `u·n < 0` for all `n in N(x)`. If `r` is a root with `r·x > 0` and `n in N(x)`, then the reflected point `x - 2(r·x)/(r·r) r` is in `K`, so `r·n >= 0`. Hence `N(x) ⊆ C_x := {n : r·n >= 0 for all roots r with r·x > 0}`.

Let `Ω` be the union of the `W`-orbits of the six fundamental coweights (`|Ω| = 27+72+216+720+216+27 = 1278`). Let `x != 0`. It lies in a closed Weyl chamber, so `x = Σc_kω_k` with `ω_k in Ω` the generators of the chamber and `c_k >= 0`, not all `0`. Take `k` with `c_k > 0`. A root `r` with `r·ω_k > 0` is nonnegative on the chamber, so `r·x > 0`. Hence `C_x ⊆ C_{ω_k}`. The set `C_{ω_k}` is an intersection of closed half-spaces bounded by root hyperplanes, so it is a union of closed chambers and every element is a nonnegative combination of elements of `C_{ω_k} ∩ Ω`. (It contains the chamber of `x`. A point of `C_{ω_k}` lies in a closed chamber inside `C_{ω_k}`: `C_{ω_k}` is a cone with nonempty interior, so the point is a limit of points of its interior off all root hyperplanes, each lying in an open chamber contained in `C_{ω_k}`, and there are finitely many chambers.) So if `y·n > 0` for all `n in C_{ω_k} ∩ Ω`, then `y·n > 0` for all `n in N(x)`, and `-y` illuminates `x`.

The artifact `e6_illumination_certificate.py` lists 54 vectors `y` by their integer coefficients in the basis of simple roots, and checks, in integer arithmetic, that for each `ω in Ω` one of them satisfies `y·n > 0` for all `n in C_ω ∩ Ω`. It constructs the 72 roots and the 1278 coweights from the Cartan matrix and runs in about a second. So `I(K) <= 54`. ∎

**Checks of the certificate.** `e6_check_independent.py` was written by an agent that had only the finite statement and the 54 vectors, not the program above. It confirms the statement in another model of `E_6`, and again by going through all 51840 chambers and all their faces. No shorter list satisfies this criterion: if `x != x'` lie in the union of the two orbits of size 27, all roots take values in `{-1,0,1}` on both, so `x-x' in C_x` and `x'-x in C_{x'}`, and one `y` cannot be positive on both. This is a limit of the criterion, not a lower bound for `I(K)`.

The covering form of the statement follows from [[op-illumination-equals-covering]].
