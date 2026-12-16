---
rg: 2
id: central-extension-left-right-sofic-iff-char-splits-proof
kind: route
title: The largest coordinate gives the function, and the function together with the action for the quotient separates every element outside the stabilizer
target: central-extension-left-right-sofic-iff-char-splits
requires:
  - sofic-bernoulli-shift-forces-sofic-set-action
---

**`chi` is a homomorphism.** `chi((u,u')(w,w')) = q(u) q(w) q'(w')^(-1) q'(u')^(-1) = chi(w,w') chi(u,u')`, since `chi(w,w')` is central. It is onto `Z`, and its kernel is `P_E = {(u,u') : q(u) = q'(u')}`, the stabilizer of the unit of `E` in the left-right action. That action is transitive, so it is the action on `G/P_E`.

**1 implies 3.** By Proposition 4.1 of Gao, Kunnawalkam Elayavalli and Patchell, https://arxiv.org/abs/2401.04945, the shift of `G` on `[0,1]^(G/P_E)`, `(gy)(c) = y(g^(-1)c)`, is sofic. (They omit the proof. In short: the definition gives a finite set `A` with almost an action of `G`, and for most `s` in `A` an injection `p_s` of a finite part of `G/P_E` into a finite set `B`, compatible with the action. Take a finite model `L` of the base, let `G` act on the first factor of `A x L^B`, and label `(s,w)` by `c -> w(p_s(c))`. Injectivity gives the product measure. Multiply by a sofic approximation of `G`.) For almost every `y` the numbers `y(p P_E)`, `p` in `P/P_E`, are distinct. Let `h(y) = chi(p)` for the `p` where the largest of them occurs. For `p_0` in `P` we have `(p_0 y)(p P_E) = y(p_0^(-1) p P_E)`, so `h(p_0 y) = chi(p_0) h(y)`. `h(y)` is uniform on `Z`.

The co-induced space is `C = {c: G -> Z with c(g p^(-1)) = chi(p) c(g) for p in P}` with `(gc)(k) = c(g^(-1)k)`. A choice of coset representatives identifies it with a product of copies of `Z` over `G/P`, and the measure is the product of the uniform measures. The map `y -> (g -> h(g^(-1) y))` goes into `C`, since `h(p g^(-1) y) = chi(p) h(g^(-1)y)`, and it is equivariant. The values at different cosets of `P` use disjoint sets of coordinates of `y`, so they are independent and uniform. So `C` is a factor of a sofic action, hence sofic.

**3 implies 2.** On `C` let `h(c) = c(1)`. Then `h(pc) = c(p^(-1)) = chi(p) c(1)`.

**2 implies 1.** `G` is residually finite, so it is sofic. By item 4 of `sofic-bernoulli-shift-forces-sofic-set-action`, the action on `G/P_E` is sofic if for every `m` in `G` outside `P_E` there is a sofic action of `G` with a `P_E`-invariant function that is not `m`-invariant.

- Let `m` be in `P`, not in `P_E`. In the action of item 2, `h` is `P_E`-invariant, and `h(mx) = chi(m) h(x)` is different from `h(x)` for almost every `x`.
- Let `m` be outside `P`. `P` is the stabilizer of the unit in the left-right action of `G` on `U`, which is sofic by assumption. So the shift on `[0,1]^(G/P)` is sofic, by the same Proposition 4.1. The coordinate at the coset `P` is `P`-invariant, hence `P_E`-invariant, and it is not `m`-invariant. ∎

**The remark on `F_2 x F_2`.** If `E` is not left-right sofic, take `q`, `q'` for which item 1 fails. By item 3 the co-induced action of `F x F'` is not sofic. `F x F'` embeds into `F_2 x F_2`, and co-induction to the larger group gives an action whose restriction has the nonsofic action as a factor.
