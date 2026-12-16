---
rg: 2
id: bernoulli-over-hyperlinear-groups-via-s-infinity
kind: route
title: The base R is the group algebra of the finitary symmetric group, and any embeddable base is approximated by R
target: bernoulli-over-hyperlinear-groups-is-embeddable
requires:
  - wreath-products-of-hyperlinear-are-hyperlinear
---
**Base `R`.** Let `S` be the group of permutations of the positive integers that move only finitely many of them. It is locally finite, hence amenable and hyperlinear, and all its conjugacy classes except that of 1 are infinite. So `L(S)`
is the hyperfinite II_1 factor `R`. The crossed product `P` of `R^(X)` by `H` is `L(S wr_X H)`, with the same trace. By the premise `S wr_X H` is hyperlinear, so `P` embeds in an ultrapower of `R`.

**General base.** Let `omega` be a free ultrafilter on the positive integers and regard `M` as a subalgebra of the ultrapower `R^omega`. For `m` in `M` choose a bounded sequence `(m_n)` in `R` that represents it. For `x` in `X` write `m^x` for the copy of `m` in
the factor at `x`, and `u_h` for the unitaries of the crossed product. Let `B` be the free *-algebra on symbols `m^x` and `u_h`, for `m` in `M`, `x` in `X` and `h` in `H`. It maps to the crossed product of `M^(X)` by `H`, with weakly dense image. It also maps to the ultrapower
`P^omega`, by sending `m^x` to the class of `(m_n^x)` and `u_h` to `u_h`. The adjoint `(m^x)*` goes to `(m*)^x` in the crossed product and to the class of `((m_n*)^x)` in `P^omega`, so below a letter `m_i` may also
stand for an adjoint, with the adjoint sequence as its representative.

Both maps give the same trace. By the covariance relation, which holds on both sides, a word can be written as `m_1^(x_1) ... m_r^(x_r) u_h`, where the upper index is the place. Its trace is `0` if `h != 1`. If `h = 1`, it is the product over the places `x` of the traces of the ordered products of the `m_i` with
`x_i = x`. On the side of `P^omega` this is the limit along `omega` of the same expression with `m_i` replaced by its `n`-th representative, and by the choice of representatives the limit is the same number.

So the crossed product of `M^(X)` by `H` embeds in `P^omega`, preserving the trace. As `P` is embeddable, every von Neumann subalgebra of `P^omega` with separable predual is
embeddable, and the crossed product has separable predual. QED

**Bernoulli actions.** Take `M = L^infinity(Y)`, which is abelian and hence embeddable, and `X = H` with trivial stabilizers.
