---
rg: 2
id: tree-groups-have-no-regular-invisible-projections-proof
kind: route
title: "A norm continuous path of unitary representations leads from the regular representation to one that contains the trivial one, and a projection cannot appear on the way"
target: tree-groups-have-no-regular-invisible-projections
requires: []
---

**1. The path for one tree** (that of Pimsner, after Julg and Valette). Let `V` be the set of vertices, `L` the representation of `G` on `ℓ²(V)`, and `t` in `[0,1]`. For neighbours `x, y` let `c_t(x,y)` be the unitary operator that fixes `δ_z` for `z ≠ x, y` and turns the plane of `δ_x, δ_y` by the angle `a = tπ/2`:

    c_t(x,y) δ_y = cos(a) δ_y + sin(a) δ_x,      c_t(x,y) δ_x = cos(a) δ_x - sin(a) δ_y.

Then `c_t(y,x) = c_t(x,y)^-1` and `L(g) c_t(x,y) L(g)^-1 = c_t(gx,gy)`. For any two vertices let `c_t(x,y)` be the product of the operators `c_t(x_(i-1), x_i)`, in this order, along the path `x = x_0, x_1, ..., x_k = y` without backtracking. In a tree every path is turned into this one by deleting steps back and forth. So `c_t(x,y) c_t(y,z) = c_t(x,z)`. Fix a vertex `o` and put `R_t(g) = c_t(o,go) L(g)`. Then

    R_t(g) R_t(h) = c_t(o,go) c_t(go,gho) L(gh) = R_t(gh),

so `R_t` is a unitary representation. For fixed `g` it depends on `t` continuously in the operator norm, as a finite product of such operators. `R_0 = L`. And `c_1(x,y) δ_y = δ_x` for neighbours, so `R_1(g) δ_o = c_1(o,go) δ_go = δ_o`: `R_1` contains the trivial representation.

**2. The path for `m` trees.** Let `R_t` now be the tensor product of these representations for the `m` trees. It is norm continuous in `t` for fixed `g`, and `R_1` contains the trivial representation. `R_0` is the representation on `ℓ²(V_1 × ... × V_m)`, a direct sum of representations on `ℓ²(G/S)` with `S` amenable.

**3. Part 1.** Let `λ(r) = 0`, and let `σ` be any unitary representation of `G`. As `σ ⊗ R_t` is unitary, it extends to `C*(G)` with norm at most 1. So `t ↦ (σ ⊗ R_t)(a)` is norm continuous for `a` in the group ring, hence for all `a` in `C*(G)`, and for matrices over it. So `P_t = (σ ⊗ R_t)(r)` is a norm continuous path of projections.

*`P_0 = 0`.* First, `ℓ²(G/S)` is weakly contained in `λ` for amenable `S`. For a finite nonempty subset `F` of `S` let `ξ_F` in `ℓ²(G)` be `|F|^(-1/2)` times its indicator function. Then `<λ(g) ξ_F, ξ_F> = |gF ∩ F| / |F|`. This is 0 for `g` outside `S`, and along a Følner sequence of `S` it tends to 1 for `g` in `S`. So these coefficients tend to `<g δ_S, δ_S>` for every `g` in `G`, and `δ_S` is a cyclic vector of `ℓ²(G/S)`. Hence `R_0` is weakly contained in `λ`, and `σ ⊗ R_0` in `σ ⊗ λ`. By Fell's absorption `σ ⊗ λ` is a multiple of `λ`: the unitary operator `ξ ⊗ δ_g ↦ σ(g)^-1 ξ ⊗ δ_g` carries `σ ⊗ λ` to `1 ⊗ λ`. So `P_0 = 0`.

Two projections at distance below 1 are both 0 or both not 0. So `P_t = 0` for all `t`. As `σ` is contained in `σ ⊗ R_1`, also `σ(r) = 0`. This holds for all `σ`, so `r = 0`.

**4. Idempotents.** *If `P` in `A` is an idempotent and `λ(P) = 0`, then `P = 0`.* In a C*-algebra there is a projection `r` with `rP = P` and `Pr = r`, the projection to the range of `P`. So `λ(r) = λ(P) λ(r) = 0`, hence `r = 0` by part 1, and `P = rP = 0`.

**5. Part 2.** Let `K` be a nonempty open and closed subset of the spectrum of `a`. Take a cycle in the complement of the spectrum that goes once around `K` and not around the rest, and

    P = (1/2πi) ∮ (z - a)^-1 dz.

By the Riesz functional calculus `P` is an idempotent that commutes with `a`, and the spectrum of `a` in the algebra `PAP` is `K`. As `K` is not empty, `P ≠ 0`. The spectrum of `λ(a)` lies in the spectrum of `a`. Suppose that it does not meet `K`. Then `(z - λ(a))^-1` is holomorphic on and inside the cycle, so `λ(P) = 0` by Cauchy's theorem, and `P = 0` by step 4. This is a contradiction.

**6. Part 3.** By the companion linearization, `f(z) ⊕ 1 = E(z) (zB - C) F(z)` with an identity matrix `1` of some size, and with polynomials `E, F` that have polynomial inverses. So we may assume that `f(z) = zB - C`. Let `R(z)` be its inverse, which exists for `z` near the unit circle, and

    U = (1/2πi) ∮ R(z) dz,      P = UB,      P' = BU,

over the unit circle. From `R(z) - R(w) = (w - z) R(z) B R(w)`, used on two circles of slightly different radius, `P` and `P'` are idempotents. For `|w| < 1` let `S(w) = (1/2πi) ∮ R(z)/(z - w) dz`. Writing `wB - C = (zB - C) - (z - w)B` gives

    S(w) (wB - C) = 1 - P,      (wB - C) S(w) = 1 - P'.

In the regular representation `R` extends holomorphically to a neighbourhood of the disc, so `λ(U) = 0` and `λ(P) = 0`. By step 4, `P = 0`. Then `P' = P'P' = B(UB)U = 0`. So `S(w)` is the inverse of `wB - C`. QED

**Sources.** The path of step 1 is that of M. Pimsner, *Cocycles on trees*, J. Operator Theory 17 (1987), 121-128, Lemma 1, after P. Julg and A. Valette, *K-theoretic amenability for SL_2(Q_p), and the action on the associated tree*, J. Funct. Anal. 58 (1984), no. 2, 194-215. E. Guentner and N. Higson, *Weak amenability of CAT(0)-cubical groups*, arXiv:math/0702568, Section 3, have it for all CAT(0) cube complexes. The step from a path to projections in step 3 follows J. Cohen (J. Funct. Anal. 33 (1979), 211-216), M.-D. Choi (Pacific J. Math. 87 (1980), 41-48) and R. Ji and S. Pedersen (*Certain full group C\*-algebras without proper projections*, J. Operator Theory 24 (1990), 239-252). Steps 1 and 3 are complete here. The papers of Julg and Valette and of Cohen are cited through the others; we have not opened them. Fell's absorption, the Riesz functional calculus and the companion linearization are standard.
