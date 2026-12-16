---
rg: 2
id: linear-sofic-el-over-group-ring-gives-hyperlinear-proof
kind: route
title: "A unitary model that kills no involution embeds the perfect group on the diagonal"
target: linear-sofic-el-over-group-ring-gives-hyperlinear
requires: [char-two-elementary-rank-models-give-unitary-models]
---

This is Corollary 8 of *A group which is not linearly sofic* (GPT-6.3 Astra with Gabor Elek). The text was moved here on 2026-12-15 from `el80-over-double-ring-not-lin-sofic-via-elek`.

Let `L` be perfect and generated as a monoid by `d - 1` elements, `R = F_q[L]`, `m >= 8d`. The monoid generators and `1`
generate `R` as an `F_q`-algebra, so `d` elements suffice. Suppose `EL_m(R)` is linear sofic over a field of characteristic zero. Let `pi` be
the homomorphism from `char-two-elementary-rank-models-give-unitary-models`; it kills no element of order two.

- *The diagonal copy of `L`.* For `g in L` let `iota(g) = diag(g, 1, ..., 1)`. For a unit `x` of `R` let `d_ij(x)` be the diagonal matrix with `x` in
  place `i`, `x^(-1)` in place `j` and `1` elsewhere. It lies in `EL_m(R)`: with `w(x) = e_ij(x) e_ji(-x^(-1)) e_ij(x)` one has
  `d_ij(x) = w(x) w(-1)`. For `x, y in L`, `[d_12(x), d_13(y)] = iota([x, y])`. Since `L` is perfect, `iota(L) <= EL_m(R)`.
- *It survives.* For `g != 1` in `L`, `[iota(g), e_12(1)] = e_12(g) e_12(-1) = e_12(g - 1)`. This has order two, because `g - 1 != 0` in `F_q[L]` and
  `2 = 0`. So `pi(e_12(g - 1)) != 1`, and hence `pi(iota(g)) != 1`.

So `pi o iota` embeds `L` in the unitary group of a tracial matrix ultraproduct, and `L` is hyperlinear.
