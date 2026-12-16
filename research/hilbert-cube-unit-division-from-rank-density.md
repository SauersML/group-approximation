---
rg: 2
id: hilbert-cube-unit-division-from-rank-density
kind: route
title: Ranks are dense in every unital simple non-elementary algebra, and on a Bauer simplex this divides the unit
target: hilbert-cube-bauer-strict-comparison-divides-unit
requires:
  - ranks-are-dense-on-traces-of-simple-algebras
  - bauer-strict-comparison-pure-iff-divisible-unit
---

The theorem used is Thiel's, as cited in `ranks-are-dense-on-traces-of-simple-algebras`. Let `A` be as in the target. `T(A)` is a nonempty Bauer simplex, and `A` is unital, simple and non-elementary. By the
theorem, every continuous strictly positive affine function on `T(A)` is a uniform limit of rank functions of positive elements of matrix algebras over `A`. This is statement (b) of
`bauer-strict-comparison-pure-iff-divisible-unit`; the other hypotheses of that page (separable, exact, strict comparison) are among those of the target. Its statement (e) is the target. The argument does not use
that the extreme boundary is a Hilbert cube, nor nuclearity. ∎
