---
rg: 2
id: jacobian-conjecture-fails-in-dimension-three-and-up-proof
kind: route
title: Alpöge's map has constant Jacobian determinant and takes one value three times
target: jacobian-conjecture-fails-in-dimension-three-and-up
requires: []
---

**Proof for `n = 3`.** Let `F = (F1, F2, F3)` be the map in the claim. It has integer coefficients, so it is defined over
every field `K` of characteristic 0.

1. Expanding the determinant of the matrix of the nine partial derivatives gives the constant `-2`. This is a finite
   computation with polynomials in `x, y, z` with integer coefficients.
2. `F(0, 0, -1/4) = F(1, -3/2, 13/2) = F(-1, 3/2, 13/2) = (-1/4, 0, 0)`.

By 2 the map is not injective, so it has no inverse of any kind.

**Proof for `n > 3`.** Take `(F1, F2, F3, x_4, ..., x_n)`. The determinant is still `-2`, and the three points, filled up
with zeros, still have one common image. QED

**Sources.** The map: announced by Levent Alpöge, July 2026. We did not see the announcement itself and took the map from
the papers that study it: Shuhong Gao, [arXiv:2608.00222](https://arxiv.org/abs/2608.00222) (self-contained account, further examples
in every dimension above two) and A. F. Ramos, D. B. Hulak and R. J. G. B. de Queiroz, *Formal Verification of an Explicit
Counterexample to the Jacobian Conjecture*, [Archive of Formal
Proofs](https://isa-afp.org/entries/Jacobian_Counterexample.html), 20 July 2026, a machine-checked proof in Isabelle of both
steps and of the step to higher dimensions. Another elementary account: van den Essen,
[arXiv:2609.17795](https://arxiv.org/abs/2609.17795).

**What we checked (2026-12-16).** Both steps for `n = 3`, by exact arithmetic with a short program of our own: the
determinant is the constant polynomial `-2`, and the three values agree. The Isabelle files were not run here.
