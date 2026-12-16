---
rg: 2
id: ash-fibre-quadratic-selection-from-rank-density
kind: route
title: Ranks are dense, and for an inductive system of subhomogeneous algebras this is the same as the selection of near projections
target: ash-fibre-quadratic-selection
requires:
  - ranks-are-dense-on-traces-of-simple-algebras
  - rank-density-is-quadratic-trace-selection
---

The theorem used is Thiel's, as cited in `ranks-are-dense-on-traces-of-simple-algebras`. The limit `A` of the target is unital, simple and non-elementary, and `T(A)` is not empty. So every continuous affine function `f > 0` on `T(A)` is a uniform limit of rank functions of
positive elements of matrix algebras over `A`. For an injective unital system of separable unital subhomogeneous algebras with such a limit, `rank-density-is-quadratic-trace-selection` says that this is equivalent to the assertion of the target
(Section 2 of the artifact there, where (2) is word for word the pair of inequalities of the target). ∎
