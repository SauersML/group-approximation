---
rg: 2
id: central-extension-left-right-sofic-iff-char-splits-proof
kind: route
title: The largest coordinate gives the function, and the function together with the action for the quotient separates every element outside the stabilizer
target: central-extension-left-right-sofic-iff-char-splits
requires:
  - sofic-bernoulli-shift-forces-sofic-set-action
  - gaussian-left-right-action-finite-iff-ce
  - hyperlinear-groups-are-left-right-sofic
  - stable-finite-actions-sofic-actions-weakly-finite
---

**`chi` is a homomorphism.** `chi((u,u')(w,w')) = q(u) q(w) q'(w')^(-1) q'(u')^(-1) = chi(w,w') chi(u,u')`, since `chi(w,w')` is central. It is onto `Z`, and its kernel is `P_E = {(u,u') : q(u) = q'(u')}`, the stabilizer of the unit of `E` in the left-right action. That action is transitive, so it is the action on `G/P_E`.

**1 implies 3.** By Proposition 4.1 of Gao, Kunnawalkam Elayavalli and Patchell, https://arxiv.org/abs/2401.04945, the shift of `G` on `[0,1]^(G/P_E)`, `(gy)(c) = y(g^(-1)c)`, is sofic. (They omit the proof. In short: the definition gives a finite set `A` with almost an action of `G`, and for most `s` in `A` an injection `p_s` of a finite part of `G/P_E` into a finite set `B`, compatible with the action. Take a finite model `L` of the base, let `G` act on the first factor of `A x L^B`, and label `(s,w)` by `c -> w(p_s(c))`. Injectivity gives the product measure. Multiply by a sofic approximation of `G`.) For almost every `y` the numbers `y(p P_E)`, `p` in `P/P_E`, are distinct. Let `h(y) = chi(p)` for the `p` where the largest of them occurs. For `p_0` in `P` we have `(p_0 y)(p P_E) = y(p_0^(-1) p P_E)`, so `h(p_0 y) = chi(p_0) h(y)`. `h(y)` is uniform on `Z`.

The co-induced space is `C = {c: G -> Z with c(g p^(-1)) = chi(p) c(g) for p in P}` with `(gc)(k) = c(g^(-1)k)`. A choice of coset representatives identifies it with a product of copies of `Z` over `G/P`, and the measure is the product of the uniform measures. The map `y -> (g -> h(g^(-1) y))` goes into `C`, since `h(p g^(-1) y) = chi(p) h(g^(-1)y)`, and it is equivariant. The values at different cosets of `P` use disjoint sets of coordinates of `y`, so they are independent and uniform. So `C` is a factor of a sofic action, hence sofic.

*Sections.* For `k = (v,v')` in `G` put `e_k = q(v) q'(v')^(-1)`. For `p` in `P` we have `e_(k p^(-1)) = chi(p)^(-1) e_k`. So for `c` in `C` the element `c(k) e_k` depends only on the coset `kP`, that is, on the image of `e_k` in `U`, and it defines a section `s_c: U -> E`. The map `c -> s_c` is a bijection onto the sections and carries the measure to the invariant one. Since `e_k = q(u) e_(g^(-1)k) q'(u')^(-1)` for `g = (u,u')`, the action becomes the formula in the statement.

**3 implies 2.** On `C` let `h(c) = c(1)`. Then `h(pc) = c(p^(-1)) = chi(p) c(1)`.

**2 implies 1.** `G` is residually finite, so it is sofic. By item 4 of `sofic-bernoulli-shift-forces-sofic-set-action`, the action on `G/P_E` is sofic if for every `m` in `G` outside `P_E` there is a sofic action of `G` with a `P_E`-invariant function that is not `m`-invariant.

- Let `m` be in `P`, not in `P_E`. In the action of item 2, `h` is `P_E`-invariant, and `h(mx) = chi(m) h(x)` is different from `h(x)` for almost every `x`.
- Let `m` be outside `P`. `P` is the stabilizer of the unit in the left-right action of `G` on `U`, which is sofic by assumption. So the shift on `[0,1]^(G/P)` is sofic, by the same Proposition 4.1. The coordinate at the coset `P` is `P`-invariant, hence `P_E`-invariant, and it is not `m`-invariant. ∎

**4 implies 6.** Let `F_0 = F * F'`, mapped onto `E` by `q` and `q'`. By `gaussian-left-right-action-finite-iff-ce`, for `M = L(E)`, the shift of `F_0 x F_0` over `E` with Gaussian base is weakly contained in finite actions. Restrict it to `F x F'`: finite actions restrict to finite actions, so the shift of `G` over `E = G/P_E` with Gaussian base is weakly contained in finite actions. The construction in "1 implies 3", with the real part of the coordinates in place of `y`, shows that the co-induced action is a factor of it.

**6 implies 5.** Take `h(c) = c(1)`, as in "3 implies 2".

**5 implies 4.** Let `X` and `h` be as in item 5, let `w` be a character of `Z`, and let `f` in `L^2(X)` be `f(x) = w(h(x))`, a unit vector. Let `G` act on `L^2(X)` by `(gf)(x) = f(g^(-1)x)`. For `p` in `P` we have `pf = w(chi(p))^(-1) f`. Put `s(g) = <gf, f>`.

Since `h` has finitely many values and `X` is weakly contained in finite actions, `s` is a limit of coefficients of finite-dimensional representations of `G`. So it extends to a state of `C*(F) (x)_min C*(F')`. As `F` is free and `q'` is onto, there is a homomorphism `k: F -> F'` with `q' k = q`. For `u, v` in `F` the element `(v, k(v))` is in `P_E`, so it fixes `f`, and with `t(u) = s(u,1)`

`s(u, k(v)) = s((u v^(-1), 1)(v, k(v))) = t(u v^(-1))`, and `t(v u v^(-1)) = s((v,k(v)) (u,1) (v,k(v))^(-1)) = t(u)`.

So `t` is a trace on `C*(F)`. Compose the state with the map `C*(F) -> C*(F')` induced by `k`. After identifying the second factor with its opposite algebra by `v -> v^(-1)`, the map `a (x) b^op -> t(ab)` is continuous on `C*(F) (x)_min C*(F)^op`. By Kirchberg's theorem (Brown and Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Theorem 6.2.7) `t` is amenable. So there is a homomorphism `T` from `F` to the unitary group of an ultrapower of the hyperfinite II_1 factor with trace `tr T(u) = t(u)`.

If `q(u) = 1`, then `(u,1)` is in `P_E`, so `t(u) = 1` and `T(u) = 1`. So `T` factors through `E`. If `q(u) = z` is in `Z`, then `(u,1)` is in `P` with `chi(u,1) = z`, so `t(u) = w(z)^(-1)`, and `T(u)` is this scalar. The characters `w` of `Z` separate its elements. The direct sum of these homomorphisms over all `w`, together with one coming from an embedding of `U` into such a unitary group, is an injective homomorphism from `E` to the unitary group of an ultrapower of the hyperfinite II_1 factor. So `E` is hyperlinear.

**The statements on stability.** If `G` is stable in finite actions, every sofic action of `G` is weakly contained in finite actions (`stable-finite-actions-sofic-actions-weakly-finite`). So item 2 implies item 5, and with "5 implies 4 implies 6 implies 3" all six items are equivalent. A hyperlinear `U` is left-right sofic (`hyperlinear-groups-are-left-right-sofic`), so the assumption on `U` in items 1 to 3 holds. ∎

**The remark on `F_2 x F_2`.** If `E` is not left-right sofic, take `q`, `q'` for which item 1 fails. By item 3 the co-induced action of `F x F'` is not sofic. `F x F'` embeds into `F_2 x F_2`, and co-induction to the larger group gives an action whose restriction has the nonsofic action as a factor.
