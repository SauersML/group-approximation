---
rg: 2
id: abelian-by-line-cone-invariant-via-two-speed-limits
kind: route
title: Solve the equations of the two-speed limit level by level; the bending is constant along the fast directions, and a derivative of the limit map is an isomorphism of the rescaled groups
target: abelian-by-line-cone-first-deformation-qi-invariant
requires:
  - qi-two-speed-limits-give-conservation-laws
---
Let `f : G -> H` be a quasi-isometry and `e = min(e(G),e(H))`. If `e` is infinite, there is nothing to prove. Let `e` be finite, and take `kappa`, `Phi : G' -> H'`, `Phi(p) = exp(h(p)) a^(u(p))`, `h = h_1 + h_2 + ...`, from the theorem in `qi-two-speed-limits-give-conservation-laws`. We quote its statements as (P1) to (P4). `C_0` stands for constants that do not depend on points. We write a point of `G'` as `p = exp(w) a^t`, `w = w_1 + w_2 + ...`, `w_k` in `V_k`. Brackets of `V_i` and `V_j` lie in `V_(i+j+e)`, `e >= 1`. In particular, for `b` in `B = V_1` and `z` in `V_2`,

(1) `p b^x` has the coordinates `w_1 + xb`, `w_2 + xt Nb`, ..., `t`; `p exp(z)` has `w_1`, `w_2 + z`, ..., `t`; `p a^x` has `w`, `t + x`.

## 1. Factorisation

**Lemma 1.** There is a `C_0` such that for `i >= 1`, `w` in `V_i` with `|w| = 1`, `x` real and `lambda > 0` with `|x| <= lambda^(i+e)/C_0`, the element `exp(xw)` of `G'` is a product of at most `C_0` factors `a^(-lambda s) b^(x lambda^(1-i)) a^(lambda s)` with `|s| <= C_0`, `b` in `B`, `|b| <= C_0`.

*Proof.* First let `lambda = 1`. Choose distinct numbers `s_0, ..., s_k`, where `V_(k+2) = 0`. The linear map `(b_0, ..., b_k) -> sum_j exp(-s_j N) b_j` from `B^(k+1)` to `V` is onto (Vandermonde, and `V` is spanned by the `N^i B`). For small `x` the map `(b_j) -> (1/x) log prod_j exp(x exp(-s_j N) b_j)` is a small perturbation of it, together with its derivative, on bounded sets. So its image contains the unit ball of `V`, with bounded `b_j`. For general `lambda` use the automorphism of `G'` that multiplies `a` by `lambda` and `V_i` by `lambda^(i+e)`: `exp(xw)` is the image of `exp(x lambda^(-i-e) w)`, and `b` goes to `lambda^(1+e) b`. QED

Along such a product `u` changes by at most `C_0(1 + lambda + |x| lambda^(1-i))`, by (P1) and (P4). For `i = 2`, `lambda = |x|^(1/2)` and large `|x|` this gives

(2) `|u(p exp(z)) - u(p)| <= C_0 (1 + |z|^(1/2))` for all `p` and all `z` in `V_2`;

for bounded `z` take a fixed `lambda`.

## 2. The first level

**Step 1.** *`h_1(p) = v(w_1)` with a bilipschitz map `v : B -> B`, and in (P2) `beta(x)` is the derivative of `v(w_1 + xb)`.*

`h_1` does not change along `a`, and along `b^x` it changes by the integral of `beta`, at most `C_0|x|`. So along `exp(xw)`, `w` in `V_i`, it changes by at most `C_0 |x| lambda^(1-i)` for all large `lambda`, by Lemma 1. For `i >= 2` this is 0. So `h_1` does not change under right multiplication with `a^R` and `exp(V_2 + V_3 + ...)`, and it is a function `v` of `w_1`. The bounds are in (P2).

So `v` is differentiable almost everywhere, with an invertible derivative `dv`.

## 3. The second level

`h_2` is additive, since brackets lie in `V_3 + V_4 + ...`. So `h_2(p a^x) = h_2(p)`, and by (P2)

(3) `h_2(p b^x) - h_2(p)` is the integral of `u(p b^y) N d/dy v(w_1 + yb)` over `y` from 0 to `x`.

**Step 2.** *`h_2(p) = Q(w_1,w_2)` with a locally Lipschitz function `Q`; and `u` depends only on `w_1`, `w_2`, `t`.*

Along the factors in Lemma 1 we have `|u| <= |u(p)| + C_0 lambda` for large `lambda`. So by (3), along `exp(xw)`, `w` in `V_i`, `h_2` changes by at most `C_0 |x| lambda^(1-i) (|u(p)| + lambda)`. Let `lambda -> infinity`. For `i >= 3` there is no change; for `i = 2` the change is at most `C_0|x|`. So `h_2` is a function `Q` of `w_1, w_2`, and it is Lipschitz in `w_2`. By (3) with `t = 0` it is locally Lipschitz in `w_1`. So it is locally Lipschitz in both variables together. Now let `p, q` have the same `w_1, w_2, t`. By (1) and (3), `(u(p b^y) - u(q b^y)) N d/dy v(w_1 + yb) = 0` for almost all `y`.
If `v` is differentiable at `w_1` with invertible derivative, there is a `b` with `N dv(w_1) b` not 0, and then the last factor is not 0 for some arbitrarily small `y`. So `u(p) = u(q)`. By continuity this holds for all `w_1`.

**Step 3.** *`u = u_0(w_1) + sigma t` with a constant `sigma`, not 0; and there is an invertible linear map `M` of `V_2` with `N v(w_1) = M N w_1` (if `v(0) = 0`, as it is) and `Q(w_1,w_2) = sigma M w_2 + Q_0(w_1)`.*

Let `v` be differentiable at `w_1` with invertible derivative and `Q` at `(w_1,w_2)`. This holds almost everywhere. Divide (3) by `x` and let `x -> 0`. As `u` is continuous, for all `t` and `b`,

(4) `d_1 Q(b) + t d_2 Q(Nb) = u(w_1,w_2,t) N dv(w_1) b`.

Choose `b` with `N dv(w_1) b` not 0. So `u` is an affine function of `t`, at almost all and hence at all `(w_1,w_2)`: `u = u_0(w_1,w_2) + sigma(w_1,w_2) t`. By (P1) `|sigma|` is between `1/C_0` and `C_0`.

*`sigma` is constant.* By (2) and (1), `|u_0(w_1,w_2+z) - u_0(w_1,w_2) + t(sigma(w_1,w_2+z) - sigma(w_1,w_2))| <= C_0(1 + |z|^(1/2))` for all `t`. So `sigma` does not depend on `w_2`, and

(5) `|u_0(w_1,w_2+z) - u_0(w_1,w_2)| <= C_0(1 + |z|^(1/2))`.

By (P4) and (1), `|u_0(w_1+xb, w_2+xtNb) - u_0(w_1,w_2) + t(sigma(w_1+xb) - sigma(w_1))| <= C_0 max(1,|x|)`. By (5) the first difference is `O(1 + |xt|^(1/2))` for fixed `w_1, w_2, x, b`. Divide by `t` and let `t -> infinity`.

*`M`.* By (4), `d_2 Q(Nb) = sigma N dv(w_1) b` almost everywhere. So `dv(w_1)` maps the kernel of `N` in `B` to itself, and `N dv(w_1) b = M(w_1) N b` with an invertible map `M(w_1)` of `V_2 = NB`. So for almost all `w_1`, `Q(w_1,w_2) - Q(w_1,0) = sigma M(w_1) w_2` for all `w_2`. The left side is continuous, so `M` extends to a continuous function, and the equation holds for all `w_1`. The other half of (4) is

(6) `d_1 Q(b) = u_0(w_1,w_2) M(w_1) N b`.

For almost all `w_1` the left side is affine in `w_2`: take differences `(Q(w_1+xb,w_2) - Q(w_1,w_2))/x`, which are affine in `w_2`, and let `x -> 0`. So `u_0(w_1,.)` is affine, and by (5) it is constant. So the part of `d_1 Q(b)` that is linear in `w_2` vanishes. As `Q` is locally Lipschitz, so is `M`, and its derivative is 0 almost everywhere. So `M` is constant. From `N dv = M N` we get `N v(w_1) = M N w_1`.

**Step 4.** *If `dim V_2 >= 2`, then `u_0` is constant.* By (6) the function `M^-1 Q_0` on `B` with values in `V_2` has the derivative `b -> u_0(w_1) N b` almost everywhere. It is locally Lipschitz and `u_0` is continuous, so it is of class `C^1`. In coordinates of `V_2` its `j`-th component has the derivative `u_0 alpha_j`, where the linear functions `alpha_j` on `B` are linearly independent, since `N` maps `B` onto `V_2`. So the `j`-th component, and hence `u_0`, is a function of `alpha_j(w_1)` alone. This holds for two independent `alpha_j`. So `u_0` is constant.

## 4. The third level, if dim V_2 = 1

**Step 5.** *`u_0` is constant in this case too.* Here `V_3` is not 0, since `N` has rank at least 2, and `dim V_3 = 1`. Choose `y_1` in `B` with `y_2 = N y_1` not 0, and put `y_3 = N y_2`; it is not 0. Write `Nb = alpha(b) y_2`. `M` is a number `m`, not 0. By (6), `u_0` is a function of `alpha(w_1)`. The bracket of `H'` maps `V_1 x V_1` to `V_3` if `e = 1`, by a form `omega_H = kappa psi_H`; put `omega_H = 0` if `e > 1`. All other brackets lie in `V_4 + V_5 + ...`. So by (P2) and `exp(v)exp(v') = exp(v + v' + [v,v']/2 + ...)`, the derivative of `h_3` along `p b^x` is

`F_b = (m u^2/2) alpha(b) y_3 + (1/2) omega_H(v, d_b v)`, and `h_3` is constant along `a`.

`F_b` depends only on `w_1` and `t`. We use the left-invariant fields `~a`, `~b`, ... on `G'` as derivatives of distributions. `~a` is the derivative in `t`, and `~a u = sigma`. From `y_2 = [a,y_1]`, `y_3 = [a,y_2]` we get

`~y_2 h_3 = ~a F_(y_1) = m sigma u y_3`, `~y_3 h_3 = m sigma^2 y_3`, and `~w h_3 = 0` for `w` in `V_k`, `k >= 4`.

`[y_1,y_2]` lies in `V_4 + V_5 + ...`. So

`0 = ~y_1 (~y_2 h_3) - ~y_2 (~y_1 h_3) = m sigma (~y_1 u) y_3 - ~y_2 F_(y_1)`.

`F_(y_1)` does not depend on `w_2`, so the last term is 0 by (1). So `~y_1 u = 0`. As `u = u_0(alpha(w_1)) + sigma t`, `u_0` is constant.

## 5. Conclusion

`u(1) = 0`, so `u(p) = sigma t`. In particular `u` is 0 on the lines `b^x`. By (P3), `kappa = 1`. By (P1) and (P2),

(7) `Phi(q a^x) = Phi(q) a^(sigma x)`; `Phi(q b^x) = Phi(q) nu(x)`, `nu^-1 dnu/dx = d/dx v(q_1 + xb)`, where `q_1` is the `B`-coordinate of `q`.

Let `v` be differentiable at `w_1` with invertible derivative `P`, and let `p = exp(w_1)`. Let `theta_lambda` be the automorphism of `G'`, and also of `H'`, that multiplies `a` by `lambda` and `V_i` by `lambda^(i+e)`. Put `Phi_lambda(g) = theta_lambda^-1 ( Phi(p)^-1 Phi(p theta_lambda(g)) )`. It satisfies (7) with the same `sigma` and with `v_lambda(q_1) = lambda^(-1-e) ( v(w_1 + lambda^(1+e) q_1) - v(w_1) )` in place of `v`. For `lambda -> 0`, `v_lambda` tends to `P`, uniformly on bounded sets, and its derivatives along lines are bounded.
So the iterated integrals that give `nu(x)` converge to those for `P`, and by (7), applied to one factor after the other, `Phi_lambda(g)` converges for every product `g` of elements `a^x`, `b^x`, that is, for every `g` in `G'`. The limit `Phi_0` satisfies `Phi_0(q a^x) = Phi_0(q) a^(sigma x)` and `Phi_0(q b^x) = Phi_0(q) exp(x P b)` for all `q`. So it is a homomorphism `G' -> H'`. It is a pointwise limit of continuous maps, so it is measurable, and a measurable homomorphism of Lie groups is continuous. It is onto, because `a` and `PB = B` generate `H'`. As the dimensions agree, it is an isomorphism.

Let `phi` be its derivative: `phi(a) = sigma a`, `phi(b) = Pb`. From `[a,v] = Nv` in both groups, `phi(Nv) = sigma N phi(v)`, so `phi` maps `V_i` to `V_i`, and it is a graded automorphism of the Lie algebra of `C`. From `[v,w] = psi(v,w)` in both groups (`kappa = 1`), `phi(psi_G(v,w)) = psi_H(phi(v),phi(w))`. At least one of the two is not 0, so both are not 0, and `e(G) = e(H) = e`. QED

## 6. The corollaries

1. Let `C` be as in the theorem and `G` quasi-isometric to `C`. The cone of `G` is `C`, by Pansu. By the theorem `e(G)` is infinite, so `n_g` is abelian. Put `A = ad(a)` on `n_g`; then `g^k = A^(k-1) n_g` for `k >= 2`. As a graded module over `R[N]`, `V` is a direct sum of cyclic modules generated by `b_1, ..., b_d` in `B`, with `N^(l_i) b_i = 0`. Lift `b_i` to `n_g`. The class of `A^(l_i) b_i` in the graded algebra is 0, so it lies in `g^(l_i+2) = A^(l_i+1) n_g`, and it equals `A^(l_i) A w_i` for some `w_i` in `n_g`. Replace `b_i` by `b_i - A w_i`. Then `A^(l_i) b_i = 0`, and the elements `A^j b_i`, `j < l_i`, are a basis of `n_g`, since their classes are one. So `g` is isomorphic to the algebra of `C`.
For `R^k` and (Heisenberg group) `x R^k` the class of `G` is that of the cone, at most 2, and `G` is isomorphic to its cone.
A finitely generated group quasi-isometric to `C` has polynomial growth, so by Gromov's theorem it has a torsion-free nilpotent subgroup of finite index. This is a lattice in its Malcev completion, which is quasi-isometric to `C`.

2. For `L_n` a graded automorphism maps `a` to `lambda a + tau y_1` and `y_1` to `mu y_1`, so `y_i` to `lambda^(i-1) mu y_i`. So it multiplies `psi : V_i x V_j -> V_(i+j+e)` by a number that depends only on `lambda, mu, e`.

3. We write `12 = 3` for `[x_1,x_2] = x_3`, with the numbering of https://arxiv.org/abs/2008.01211, Tables 3 and 4, which differs from de Graaf's for some of the algebras, and `a = x_1`, `y_1 = x_2`, `y_2 = x_3`.
 - Cone `l_{6,3}`, `V_1 = <x_2,x_5,x_6>`, `V_3 = <x_4>`: `psi = 0` for 3; `25 = 4` for 5; `56 = 4` for 10; `e = 1` for the last two. The form `psi` on `V_1` has the kernel `x_6` for 5 and `x_2` for 10. A graded automorphism maps `<x_5,x_6>`, the kernel of `N` in `V_1`, to itself. The first kernel lies in it, the second does not.
 - Cone `l_{6,25}`: `psi = 0` for 25, and `24 = 5` for 23.
 - Cone `l_{6,7}`, `V_1 = <x_2,x_6>`: `psi = 0` for 7; `23 = 5`, `e = 1` for 6 and for 11 (where `26 = 5` belongs to a later term); `26 = 5`, `e = 2` for 12; for 13, `26 = 4`, `36 = 5`, `e = 1`, and `psi` is not 0 on `V_1 x V_1`, while it is 0 there for 6 and 11.
 - Cone `l_{6,18}`: see Corollary 2 and `filiform-cone-first-deformation-is-qi-invariant`.

**In coordinates.** This is not used above. For every `G` with a cone as in the theorem one can choose the basis such that `[a,v] = Nv` holds exactly. Let `A = ad(a)`. By the definition of `e >= 1`, `[n_g,g^k]` lies in `g^(k+2)` for `k >= 2`, and `[n_g,n_g]` in `g^3`. So `g^k = A^(k-1) n_g + g^(k+1)` for `k >= 2`, by induction on `k`, and going down from the last nonzero term, `g^k = A^(k-1) n_g`. Now the argument for Corollary 1 gives lifts `b_i` with `A^(l_i) b_i = 0`, and `N^j b_i -> A^j b_i` is the isomorphism of `V` with `n_g` that we want.
