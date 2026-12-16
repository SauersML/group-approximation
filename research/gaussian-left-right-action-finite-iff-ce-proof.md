---
rg: 2
id: gaussian-left-right-action-finite-iff-ce-proof
kind: route
title: A Gaussian matrix does not change in law when it is multiplied by independent Haar unitaries, so the two free groups can act on separate coordinates
target: gaussian-left-right-action-finite-iff-ce
requires:
  - sofic-bernoulli-shift-forces-sofic-set-action
  - stable-finite-actions-sofic-actions-weakly-finite
---

An action `X` is weakly contained in a family of actions if for all measurable `A_1,...,A_r` in `X`, finite `S` in `G` and `e > 0` there are an action `Y` in the family and measurable `B_1,...,B_r` in `Y` with `|mu(gA_i meet A_j) - nu(gB_i meet B_j)| < e` for `g` in `S`. It is enough to take the `A_i` from a dense subalgebra of the measure algebra. For the family of finite actions this makes `X` sofic: refine the `A_i` to finite partitions, use the actions on finite sets as models, and multiply by finite quotients of `G` to remove fixed points.

## Theorem 1

**If `Gauss(pi)` is weakly contained in finite actions.** Then all coefficients of the representation on `L^2` of the Gaussian space are limits of coefficients of the representations on `L^2` of finite actions: this is clear for finite linear combinations of characteristic functions, and these are dense. The representation contains the complexification of `pi`, spanned by the variables `x(xi)`. So `pi` is weakly contained in finite-dimensional representations.

**If `pi` is weakly contained in finite-dimensional representations.**

*Step 1: reduction to finite dimension.* Consider sets `A = {x : x(xi_1) in I_1, ..., x(xi_r) in I_r}` with nonzero vectors `xi_i` and intervals `I_i`. Finite unions of them form a dense subalgebra. Let finitely many such sets, `S` and `e` be given, and let `xi_1,...,xi_r` be all the vectors that occur. There is one finite-dimensional unitary representation `kappa` of `G`, with vectors `eta_i` with `Re<kappa(g) eta_i, eta_j>` as close as we like to `<pi(g) xi_i, xi_j>` for `g = h^(-1)k`, `h, k` in `S` or equal to `1`. (Take the complexification of `pi`, approximate, and take real parts.) The Gaussian vectors `(x(pi(g) xi_i))` and `(x(kappa(g) eta_i))`, over `g` in `S` or `g = 1`, have covariances that are close, so their laws are close in the weak topology. The boundaries of the sets are null for the first law, because each `x(pi(g) xi_i)` has a nondegenerate normal law. So the measures `mu(gA_i meet A_j)` are close to those of the corresponding sets for `kappa`. Hence `Gauss(pi)` is weakly contained in the family of all `Gauss(kappa)`, `kappa` finite-dimensional and unitary. It remains to treat one `kappa`.

*Step 2: separate coordinates.* A finite-dimensional unitary representation of `F x F'` is a direct sum of representations on the spaces `M_(d_k, d'_k)` of complex matrices, given by `(u,v) y = l_k(u) y r_k(v)^*` with unitary representations `l_k` of `F` and `r_k` of `F'`, `k = 1,...,N`. `Gauss(kappa)` is the action on `N`-tuples `y = (y_k)` of independent matrices with independent complex Gaussian entries, by the same formula. (Up to replacing the action by the dual one, which is isomorphic, since `kappa` is orthogonal for the real part.) Let

`X_1 = product of the U(d_k)`, `X_2 = product of the U(d'_k)`, with Haar measure, and let `Y` be the space of the tuples `y`. Let `F` act on `X_1` by `u (s_k) = (l_k(u) s_k)` and `F'` on `X_2` by `v (t_k) = (r_k(v) t_k)`. Let `G` act on `X_1 x X_2 x Y` through these actions, trivially on `Y`. The map

`(s, t, y) -> (s_k y_k t_k^*)`

is equivariant. For fixed `s` and `t` it preserves the law of `y`, because the law of a complex Gaussian matrix is invariant under multiplication by unitaries on both sides. So `Gauss(kappa)` is a factor of the action on `X_1 x X_2 x Y`.

*Step 3: finite actions.* Every p.m.p. action of a free group on a standard atomless space is a weak limit of actions that permute the dyadic intervals of some level: approximate each free generator separately, by Halmos' weak approximation theorem. (If a space has atoms, multiply it by `[0,1)` with the trivial action.) So there are such actions of `F` on `X_1` and of `F'` on `X_2` that converge weakly to the given ones. Together with the trivial action on `Y` they give actions of `G` on `X_1 x X_2 x Y` that converge weakly to the action of Step 2: this is clear on rectangles. For the finitely many generators that matter all permutations have a common level, and the others may act trivially. Each of these actions has the finite actions on products of dyadic intervals as factors, for all higher levels, and these factors generate the measure algebra. So the action of Step 2 is weakly contained in finite actions, and so is its factor `Gauss(kappa)`. ∎

## Theorem 2

**2 and 3** are equivalent by Theorem 1.

**1 implies 2.** For each free generator `a` of `F` the image of `phi(a)` in the ultrapower lifts to unitaries in matrix algebras. So there are `d_n` and representations `l_n: F -> U(d_n)` with `tr l_n(w) -> tau(phi(w))` for all `w` in `F`. Let `G` act on `M_(d_n)`, with inner product `tr(z^* y)`, by `(u,v) y = l_n(u) y l_n(v)^*`. For `w, w'` in `F`

`<(u,v) l_n(w), l_n(w')> = tr(l_n(w'^(-1) u w v^(-1))) -> tau(phi(w'^(-1) u w v^(-1))) = <pi(u,v) phi(w), phi(w')>`.

The vectors `phi(w)` span a dense subspace of `L^2(M)`, since `phi(F)'' = M`. So all coefficients of `pi` are limits of coefficients of finite-dimensional representations.

**2 implies 1.** The coefficient at the unit is `<pi(u,v) 1, 1> = tau(phi(u) phi(v)^(-1))`. It is a limit of coefficients of finite-dimensional representations of `F x F`. In such a representation the images of `C*(F)` and `C*(F)` are commuting finite-dimensional algebras, so it is continuous for the minimal tensor norm. So `(u,v) -> tau(phi(u) phi(v)^(-1))` extends to a state of `C*(F) (x)_min C*(F)`. Identify the second factor with its opposite algebra by `v -> v^(-1)`. Then `a (x) b^op -> tau(phi(ab))` is continuous on `C*(F) (x)_min C*(F)^op`. By Kirchberg's theorem (Brown and Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Theorem 6.2.7) the trace `tau o phi` on `C*(F)` is amenable: there are unital completely positive maps `psi_n: C*(F) -> M_(d_n)` with `||psi_n(ab) - psi_n(a) psi_n(b)||_2 -> 0` and `tr psi_n -> tau o phi`. They define a trace preserving homomorphism into an ultraproduct of matrix algebras, which embeds into an ultrapower of the hyperfinite II_1 factor. The homomorphism extends to the von Neumann algebra of the GNS representation of `tau o phi`. This algebra is `M`, because `tau` is faithful and `phi(F)'' = M`. ∎

## The consequences

For `M = L(Q)` we have `L^2(M) = l^2(Q)`, with `(u,v)` permuting the basis by the left-right action. The variables at the basis vectors are independent, so `Gauss(pi)` is the shift over `Q` with base a complex Gaussian variable.

So if `Q` is hyperlinear, Theorem 2 makes this shift sofic, and `sofic-bernoulli-shift-forces-sofic-set-action` makes the set action sofic. Conversely, if the set action is sofic, so is the shift, by Proposition 4.1 of Gao, Kunnawalkam Elayavalli and Patchell, https://arxiv.org/abs/2401.04945. (They omit the proof; a short one is in `central-extension-left-right-sofic-iff-char-splits-proof`, "1 implies 3".) Left-right soficity does not depend on the free covers: lift one to another and pull back.

*The test case.* Let `M_0` be a separable II_1 factor that is not Connes embeddable, and `M` its tensor product with the hyperfinite II_1 factor. `M` is not Connes embeddable, since it contains `M_0`. A tensor product of two separable II_1 factors is generated by one element (Ge and Popa, as quoted by Sherman, https://arxiv.org/abs/math/0611364), so by two self-adjoint elements `a`, `b`, which we scale to norm less than `pi`. Then `a` and `b` are functions of the unitaries `exp(ia)` and `exp(ib)`, so these generate `M`, and `phi` exists for `F = F_2`.

If `F_2 x F_2` is stable in finite actions, then every sofic action of it is weakly contained in finite actions (`stable-finite-actions-sofic-actions-weakly-finite`). By Theorem 2, `Gauss(pi)` is not. So if `Gauss(pi)` is sofic, then `F_2 x F_2` is not stable in finite actions. ∎
