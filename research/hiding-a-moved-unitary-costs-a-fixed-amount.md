---
rg: 2
id: hiding-a-moved-unitary-costs-a-fixed-amount
kind: claim
title: "If a unitary w almost fixes a full list Y of matrices and moves a unitary b, then a list in which b is hidden is harder to predict from Y, by an amount that does not depend on the size of the matrices"
distinct_from:
  no-rooms-in-matrix-algebras: "There the hidden unitary has to commute, up to a small error, with all lists of the other rooms; here nothing is assumed about b and Y together."
  lamp-rooms-group-has-no-matrix-imitation: "An earlier proof of that claim (commit 78e3865458) contains the case in which w changes the sign of b; here w moves b by any fixed amount."
---

**Notation.** `M_d` carries the normalized trace `τ`, the inner product `<x,y> = τ(x^*y)` and the norm `|x|^2 = τ(x^*x)`. A *list* is a finite family `X = (x_i)` in `M_d`, with `|X|^2 = Σ |x_i|^2`, and `XY = (x_i y_j)`, `uXu^* = (u x_i u^*)`. Lists of equal length are subtracted member by member. To *rotate* a list is to replace `(x_k)` by
`(Σ_k u_ik x_k)_i` with a unitary matrix `(u_ik)`; zeros may be added before and left out after. A list is *full* if `Σ x_i x_i^* = Σ x_i^* x_i = 1`, *bounded* if both sums are `<= 1`, and *symmetric* if `(x_i^*)` is a rotation of `(x_i)`. The *mixture* of lists with given probabilities is their concatenation, each multiplied by the square root of its probability.

**Score.** Let `X` be full and symmetric. It can be rotated to pairwise orthogonal self-adjoint members `v_h ≠ 0`, its *pieces*, of sizes `a_h = |v_h|^2`. For a list `D` put

    m_X(D) = min_F Σ_h ( Σ_(u in D) |F_h(u) - u v_h|^2 + a_h |F_h|^2 ),

where `F = (F_h)` runs through the families of linear maps `M_d -> M_d` and `|F_h|` is the Hilbert--Schmidt norm. If `D` is full and symmetric too, then `m_X(D) + m_D(X) = 1`; so `m_X(X) = 1/2`.

**Hidden list.** For a unitary `b` let `Q = (b, b^*)/√2`. For `K >= 1` let `H_K(Y, b)` be the mixture, with equal probabilities, of the `2K + 2` lists `Y`, `YYY`, `Y Q Y^k` and `Y^k Q Y` for `1 <= k <= K`. It is full and symmetric if `Y` is.

**Theorem.** For every `κ` with `0 < κ <= 2` there are `K >= 1`, `ε > 0` and `δ > 0` with the following property. Let `d >= 1`, let `w, b` be unitary in `M_d`, and let `Y` be a full symmetric list in `M_d` such that

    |wYw^* - Y| <= ε      and      |wbw^* - b| >= κ.

Then `m_Y(H_K(Y, b)) >= 1/2 + δ`.

One can take `K` the least integer with `√K >= 504/κ^2`, `ε = κ^2/(12(K+4))` and `δ = κ^4/(264^2 (2K+2))`.

**What it is for.** With the fair game of the lamp proof (version of [commit 78e3865458](https://github.com/SauersML/group-approximation/blob/78e3865458/notes/short-proof/lamps.tex)) it replaces the theorem on internal commutants for a class of pairs of Kazhdan subgroups: `branching-kazhdan-pairs-have-equal-commutants`.
