---
rg: 2
id: actions-bernoulli-on-one-factor-are-sofic-proof
kind: route
title: Codes on colourings of a sofic model lose almost no entropy, so Marton's inequality corrects them to measure preserving maps that commute exactly with the model
target: actions-bernoulli-on-one-factor-are-sofic
requires:
  - gaussian-left-right-action-finite-iff-ce
---

We may assume that every point of `Y` has positive measure. Let `alpha` be the map of a generator of `F`, or its inverse, and `beta = alpha^(-1)`.

**Models of `Lambda`.** Let `sigma_n: Lambda -> Sym(V_n)` be a sofic approximation. For a colouring `c` in `Y^(V_n)` and `v` in `V_n` let `l(v,c)` in `Y^Lambda` be `l(v,c)(x) = c(sigma_n(x)^(-1) v)`. For fixed `l_0` and `x` in `Lambda` and most `v`, `l(sigma_n(l_0)v, c)(x) = (l_0 l(v,c))(x)`. Let `c` be random with law `nu^(V_n)`. For a finite `K` in `Lambda` and most `v` the points `sigma_n(x)^(-1)v`, `x` in `K`, are distinct, so the restriction of `l(v,c)` to `K` has law `nu^K`.

**Codes.** For `eps > 0` there are a finite `K` and `A: Y^K -> Y` with `alpha(y)(1) = A(y|K)` outside a set of measure `eps`. Since `alpha` commutes with `Lambda`, `alpha(y)(x) = alpha(x^(-1)y)(1)`, which is `A((x^(-1)y)|K)` up to measure `eps`. Put `A_n(c)(v) = A(l(v,c)|K)`. For fixed `x` and most `v`, `l(v, A_n(c))(x) = A((x^(-1) l(v,c))|K)`.

**Almost no loss of entropy.** Let `B` be a code for `beta` on a finite set `K'` with error `eps'`, and then choose `A` with error `eps` so small that `|K'| eps <= eps'`. For most `v`, `B(l(v, A_n(c))|K') = c(v)` with probability at least `1 - 3 eps'`. By Fano's inequality the conditional entropy of `c` given `A_n(c)` is at most `kappa |V_n|`, where `kappa -> 0` as `eps' -> 0` and `n` is large. So `H(A_n(c)) >= (H(nu) - kappa)|V_n|`. For most `v` the law of `A_n(c)(v)` is within `eps` of `nu` in total variation. So the relative entropy of the law of `A_n(c)` with respect to `nu^(V_n)`, which is `-H(A_n(c)) - sum_v E log nu(A_n(c)(v))`, is at most `kappa' |V_n|` with `kappa' -> 0`.

**Transport.** By Marton's inequality there is a coupling of `A_n(c)` with a colouring `c'` of law `nu^(V_n)` for which the expected proportion of `v` with `A_n(c)(v)` different from `c'(v)` is at most `(kappa'/2)^(1/2)`. Let `(Omega_n, m)` be the product of `(Y^(V_n), nu^(V_n))` with the unit interval, and `pr` its projection to `Y^(V_n)`. The coupling can be realized with `c = pr(omega)` and `c' = g(omega)` for a measurable `g` with `g_* m = nu^(V_n)`. The maps `g` and `pr` go to a finite set and have the same law, and `Omega_n` has no atoms, so there is a measure preserving bijection `T` of `Omega_n` with `pr T = g`. So `pr(T omega)(v) = A_n(pr omega)(v)` except on a set of small measure in `V_n x Omega_n`.

**The action on the models.** Do this for each generator of `F`, with errors that tend to 0. This gives an action of `F` on `Omega_n` by measure preserving bijections, because `F` is free. On `V_n x Omega_n` let `F` act on the second coordinate, and let `sigma_n(l_0)` act on the first. The two commute exactly. In an ultraproduct of these spaces, for the maps `(v, omega) -> l(v, pr omega)` we obtain a map to `Y^Lambda` that carries the measure to `nu^Lambda`, is equivariant for `Lambda`, and is equivariant for every generator of `F` by the last two steps. So the action of `F x Lambda` on `X` is a factor of the limit of these actions.

**Finite sets.** Every action of a free group is weakly contained in finite actions (Kechris). So for finitely many words and a finite partition the action of `F` on `Omega_n` can be replaced by an action on a finite set `W_n`, and `V_n x Omega_n` by `V_n x W_n`. The permutations `a x 1` of `V_n x W_n`, `a` in `sigma_n(Lambda)`, and `1 x b`, `b` in `F`, commute, and they are asymptotically multiplicative. Multiply by a sofic approximation of `F x Lambda` to make them asymptotically free. So the action on `X` is a factor of the limit action of a sofic approximation, hence sofic, and so are its factors.

If `Lambda` is residually finite, take for `V_n` the quotients of `Lambda` by a decreasing sequence of normal subgroups of finite index with trivial intersection. Then `V_n x W_n` is an action of `F x Lambda` on a finite set. ∎

**The sentence on `F_2 x F_2`.** If a Gaussian action as in `gaussian-left-right-action-finite-iff-ce` is a factor of an action that is Bernoulli with finite base on `F` or on `F'`, then it is weakly contained in finite actions by the theorem. So the algebra is Connes embeddable by that claim.
