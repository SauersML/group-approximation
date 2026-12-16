---
rg: 2
id: ash-ranks-dense-via-thiel
kind: route
title: Ranks are dense in every unital simple non-elementary algebra, so also in ASH algebras
target: simple-unital-ash-algebras-realize-ranks-approximately
requires:
  - ranks-are-dense-on-traces-of-simple-algebras
---

The theorem used is Thiel's, as cited in `ranks-are-dense-on-traces-of-simple-algebras`. An algebra `A` as in the target is unital, simple and infinite-dimensional, so it is not a
matrix algebra. It has a tracial state: every subhomogeneous stage has one (replace each stage by its image in `A`, which is again subhomogeneous), and a limit of extensions of these to states of `A` is a trace. Let `f` be a continuous affine function on `T(A)` with `f > 0`, and let `η > 0`. The theorem with `ε = η/2` gives a positive
`e` in some `M_m(A)` with `|f(τ) − d_τ(e)| ≤ η/2 < η` for all `τ` in `T(A)`. This `e` is the element `y` of the target. The ASH structure is not used. ∎
