---
rg: 2
id: qi-two-speed-limits-give-conservation-laws
kind: claim
title: Seen at two well chosen speeds, a quasi-isometry of nilpotent groups converges to a continuous solution of a conservation law, and the brackets that the asymptotic cone forgets are its source term
---
**In plain words.** From far away a group loses its finer rules. But one can look at different distances in different directions. If the two distances are chosen well, the first of the lost rules stays visible, and a map that keeps all large distances turns into a wave: something is transported and conserved, and the lost rule appears as a gain or a loss.

**Setting.** Let `C` be a Carnot group whose Lie algebra is `c = Ra + V`, with an abelian ideal `V = V_1 + V_2 + ...` (graded) and `N = ad(a)` on `V`, `V_(i+1) = N V_i`. Put `B = V_1`. We assume that `N` has rank at least 2. So `C` is any Carnot group with an abelian normal subgroup of codimension 1, except `R^k` and (Heisenberg group) `x R^k`. Then `V` is the only abelian ideal of codimension 1.

Let `G` be a simply connected nilpotent Lie group with asymptotic cone `C`, and `g = g^1, g^2, ...` the lower central series of its Lie algebra. Let `n_g` be the ideal of all elements whose class in `g/g^2` lies in `B`. Its brackets vanish in the cone. If `n_g` is not abelian, let `e = e(G) >= 1` be the largest number with `[n_g ∩ g^i, n_g ∩ g^j]` contained in `g^(i+j+e)` for all `i, j >= 1`. The bracket induces bilinear maps

`psi_G : V_i x V_j -> V_(i+j+e)`, not all zero: the *first deformation term*. If `n_g` is abelian, `e(G)` is infinite.

For `kappa >= 0` let `G'` be the group on `Ra + V` with the brackets `[a,v] = Nv`, `[v,w] = kappa psi_G(v,w)`. (These are Lie brackets, because they are limits of rescaled brackets of `G`.) We write `b^x = exp(xb)`, and `~b` for the left-invariant vector field of `b`.

**Theorem.** Let `f : G -> H` be a quasi-isometry between two such groups with the same cone `C`, and let `e = min(e(G),e(H))` be finite. (If `e(G) > e`, put `psi_G = 0` in degree `e`; the same for `H`.) Then there are a constant `C_0`, a number `kappa` in `[0,1]` and a continuous map `Phi : G' -> H'`, `Phi(1) = 1`, a limit of rescalings of left translates `f(z)^-1 f(zg)` of `f` that multiply `a` by `S` and `V_i` by `T S^(i-1)`, with `S -> infinity`, `S/T -> 0`, `T/S^(e+1) -> kappa`. Write `Phi(p) = exp(h(p)) a^(u(p))` with `h(p)` in `V`.

1. *Slow direction.* `Phi(p a^x) = Phi(p) a^(s_p(x))`, where `s_p` is a bilipschitz map of `R`.
2. *Fast directions.* For `b` in `B` there is a bounded function `beta` with values in `B` (it depends on `p` and `b`, and `Phi` determines it almost everywhere) such that `Phi(p b^x) = Phi(p) nu(x) a^(u(p b^x) - u(p))`, `nu(0) = 1`, `nu^-1 dnu/dx = exp((u(p b^x) - u(p)) N) beta(x)`. The integral of `beta` over an interval of length `L` has norm at least `L/C_0`.
3. *Alternative.* `kappa = 1`, or `|u(b^x)| >= 1/2` for some unit vector `b` in `B` and some `|x| <= 1`.
4. *Growth.* `|u(p b^x) - u(p)| <= C_0 max(1,|x|)` for all `p` and all unit vectors `b`, and all bounds are uniform in `p`.

**The equation.** Let `l` be a linear function on `V` that vanishes on `kappa psi_H(V,V)`. Put `beta_b = ~b h_1`, the derivative of the `B`-part of `h`. Let `A_v = ~v l(h)` be the derivatives of `l(h)`: locally bounded functions for `v` in `B`, in general only distributions for other `v`. Then

`A_b = l( exp(uN) beta_b )` for `b` in `B`, `~a l(h) = 0`, `A_(Nv) = ~a A_v`, `~v A_w - ~w A_v = kappa A_(psi_G(v,w))` for `v, w` in `V`.

The left side of the last equation is a conservation law for the pair `(A_w, -A_v)`. The right side is the source: it comes from the bracket of `G` that the cone has forgotten.

**Example.** Let `C` be the model filiform group with basis `a, y_1, ..., y_n`, `n >= 4`, let `psi_G(y_1,y_2) = c y_4` (so `e = 1`), and `H = C`. Suppose for simplicity that `beta_(y_1) = mu` and `~a u = sigma` are constants, not 0. For the coordinates of `y_2`, `y_3` and `y_4` the equation says, after division by `mu`,

`~y_2 u = 0`, `~y_1 (sigma u) - ~y_2 (u^2/2) = 0`, `~y_1 (sigma u^2/2) - ~y_2 (u^3/6) = kappa c sigma^3`.

The second is Burgers' equation, and in the third the bracket `c` appears as a source. By the first equation `u` does not change in the direction `y_2`. By the second it does not change in the direction `y_1` either. So the left side of the third is 0, and `kappa c = 0`: the source must vanish. In a similar way `l_{5,6}` and `l_{5,7}` were separated in `nilpotent-l56-and-l57-are-not-quasi-isometric`. There the law is written on a plane in the target, and the source is a loss of the energy `u^2/2`, whose flux is `u^3/3`.

**What can be done with it.** `abelian-by-line-cone-first-deformation-qi-invariant` solves the equation for all cones `C` as above. For the second graded filiform group, where `V` is not abelian, see `second-filiform-cone-first-deformation-qi-invariant`. The later terms of the deformation, and cones without a splitting in a slow and a fast part, are open.
