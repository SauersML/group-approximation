---
rg: 2
id: actor-liftable-masa-from-internality
kind: route
title: An internal commutant has an ultraproduct of diagonal algebras as a maximal abelian subalgebra
target: actor-commutant-has-liftable-masa-in-every-model
requires: [kazhdan-commutants-are-internal, kun-thom-nonsofic-wreath]
---

Let `Gamma < G` be the Theorem E pair, `M = prod_U M_n`, `sigma : G -> U(M)` a homomorphism, `Q = sigma(G)' cap M`. The group `G` has property (T) and is finitely generated. By
`kazhdan-commutants-are-internal`, `Q = [A_n]_U` for unital *-subalgebras `A_n` of the matrix algebras.

Let `C_n` be a maximal abelian *-subalgebra of `A_n`. It contains the unit and is spanned by a finite partition of unity by projections. Put `C = [C_n]_U`, an abelian subalgebra of `Q`.
Let `x in Q` commute with `C`. Choose `x_n in A_n` with `x = [x_n]` and `sup_n |x_n| < infinity`. Let `E_n(x_n)` be the average of `u x_n u*` over the compact unitary group of `C_n`. It lies in the
commutant of `C_n` in `A_n`, which is `C_n`. Moreover

```text
|x_n - E_n(x_n)|_2 <= sup { |[x_n, u]|_2 : u in U(C_n) }.
```

The right side tends to `0` along `U`. Otherwise there are `u_n in U(C_n)` with `lim_U |[x_n, u_n]|_2 > 0`, and `[u_n] in C` does not commute with `x`. So `x = [E_n(x_n)] in C`. Hence `C` is maximal
abelian in `Q`, and it has the required form. The hypothesis (H1) of the target and the condition on the trace are not used. QED
