---
rg: 2
id: twisted-dirac-index-vanishes-on-psc-manifolds-proof
kind: route
title: "The universal cover sees the same index per dimension, and there the heat kernel dies out"
target: twisted-dirac-index-vanishes-on-psc-manifolds
requires: []
---

Let `scal >= k > 0` on `M`, `m = dim M`, `p : N -> M` the universal cover and `P = pi_1(M)`, acting on `N`.

**1. The operator.** `N` is simply connected and `BQ` is aspherical, so `f p` is null-homotopic. In case (a) it follows that `w_2(N) = p^* w_2(M) = 0`, so `N` is spin; put `w = 0`, `eta = 0`, `s = 0`. In case (b) `N` is spin because `M` is, and `p^*w = d eta` for a 1-form `eta` on `N`. Let `S = S^+ + S^-` be the spinor bundle of `N`, twisted by the trivial line bundle with the connection `d - 2 pi i s eta`, whose curvature is `-2 pi i s p^*w`. From here on only two facts are used: `N` is spin, and `p^*w = d eta`. Let `D` be its Dirac operator. It is odd, and essentially self-adjoint because `N` is complete (Chernoff 1973). So `exp(-t D^2)` is defined for `t > 0`.

**2. Bounds that don't see how `eta` grows.** The form `eta` need not be bounded on `N`, but only its differential matters locally. Let `r > 0` be smaller than half the injectivity radius of `N`; it exists because `P` acts with compact quotient. On the ball `B(x,2r)` the form `p^*w` has a primitive `eta_x` that, together with each of its derivatives, is bounded independently of `x`: integrate along the radii from `x`. The difference `eta - eta_x` is closed on the ball, so it is `d psi_x`. Multiplication by `exp(-2 pi i s psi_x)` turns `D` on this ball into an operator with coefficients bounded independently of `x`, and it changes no absolute value and no `L^2` norm. So elliptic regularity gives, with one constant `C_1` for all `x` and a fixed `j > m/2`,

    |u(x)| <= C_1 ( ||u|| + ||D u|| + ... + ||D^j u|| )      (L^2 norms on B(x,r)).

Since `||D^i exp(-t D^2)||` is finite for each `i` and `t > 0`, the operators `D^i exp(-t D^2)` map `L^2` into bounded continuous sections. So their kernels `A(x,y)` are smooth, and the `L^2` norms of `A(x,.)` and `A(.,x)` are bounded independently of `x`, uniformly for `t` in compact parts of `(0, infinity)`. Nothing more is needed about decay below.

**3. Symmetry.** Each `g` in `P` is an isometry of `N` that keeps the orientation. `N` has only one spin structure, so `g` lifts to `S`, up to a sign, and the lift keeps `S^+` and `S^-`. As `g^*eta - eta` is closed on a simply connected manifold, it is a differential, and the lift times the matching phase commutes with `D`. This gives a unitary operator `U_g`, unique up to a constant of absolute value 1. If an operator with kernel `A` commutes with all `U_g`, then `A(gx,gy) = v_g(x) A(x,y) v_g(y)^-1` with even unitary maps `v_g(x)` between the fibres, and the free constant cancels. So `str A(x,x)` is invariant under `P`, and so is `str A(x,y)B(y,x)` under `(x,y) -> (gx,gy)`, for two such operators.

**4. The trace.** Let `F` be a relatively compact measurable fundamental domain, and `T(A)` the integral of `str A(x,x)` over `F`. Let `A` and `B` be odd operators from step 2 that commute with all `U_g`. By step 2 and Cauchy-Schwarz the function `h(x,y) = str A(x,y)B(y,x)` is absolutely integrable on `F x N`. By invariance its integral over `F x N` equals the one over `N x F`. As `A` and `B` are odd, `str A(x,y)B(y,x) = - str B(y,x)A(x,y)`. So `T(AB) = -T(BA)`, and `T(A^2) = 0`.

**5. Independence of `t`.** The derivative of `T(exp(-t D^2))` is `-T(D^2 exp(-t D^2)) = -T(A^2)` with `A = D exp(-t D^2/2)`, which is odd. So it is 0.

**6. `t -> 0`.** The local index theorem says that `str` of the heat kernel at `(x,x)` tends to the top degree part of `Â(N) e^(s p^*w)` at `x`. This is a local statement, uniform on the compact closure of `F`, because by finite propagation speed the operator outside a ball around `x` changes the kernel at `(x,x)` only by less than any power of `t`; by the gauge change in step 2 it doesn't see the size of `eta`. So `T(exp(-t D^2))` tends to the integral of `Â(M) e^(s w)` over `M`.

**7. `t -> infinity`.** By the formula of Lichnerowicz, `D^2 = nabla^* nabla + scal/4 + c`, where `c` is Clifford multiplication by the curvature of the line bundle, and `||c|| <= C|s|` with `C` depending on `w` only. Let `|s| <= s_0 = k/(8(C+1))`. Then `||D u||^2 >= (k/8) ||u||^2` for all smooth `u` with compact support, and for all `u` in the domain because `D` is essentially self-adjoint. For `t >= 1` write `exp(-t D^2) = exp(-D^2/2) exp(-(t-1) D^2) exp(-D^2/2)`. With step 2 this gives `|str of the kernel at (x,x)| <= C_2 exp(-(t-1) k/8)` for all `x`. So `T(exp(-t D^2))` tends to 0.

**8. End.** By 5, 6 and 7 the integral of `Â(M) e^(s w)` is 0 for `|s| <= s_0`. For `s = 0` this is (a). In general the integral is a polynomial in `s`, so it is 0 for all `s`. QED

**Sources used.** P. Chernoff, Essential self-adjointness of powers of generators of hyperbolic equations, J. Funct. Anal. 12 (1973). The local index theorem for twisted Dirac operators and Lichnerowicz' formula are standard (for example Berline, Getzler, Vergne, Heat Kernels and Dirac Operators, chapters 3 and 4). Named from memory, not opened today.
