---
rg: 2
id: some-group-is-not-dual-surjunctive-proof
kind: route
title: The left inverse of a strict linear automaton lifts finite changes and kills a finite configuration
target: some-group-is-not-dual-surjunctive
requires:
  - direct-finiteness-fails-in-every-positive-char
---
The premise gives `G` and `a, b` in `F_p[G]` with `ab = 1` and `ba != 1`. For `c` in `F_p[G]` put
`(T_c x)(g) = sum_h c(h) x(gh)` on `F_p^G`. Then `T_c T_d = T_(cd)`, `T_c` determines `c`, and `T_c x` has finite support when
`x` has. Put `F = T_a`.

- **Surjective.** `T_a T_b = 1`.
- **Post-surjective.** Let `F(x) = y` and let `y' - y` have finite support. Put `x' = x + T_b(y' - y)`. Then `x' - x` has finite
  support, and `F(x') = y + (y' - y) = y'`.
- **Not pre-injective.** Let `d` be the indicator function of `1` and `z = T_(1 - ba) d`. Then `z(g) = (1 - ba)(g^-1)`, so `z` has
  finite support and is not `0`. But `F(z) = T_(a - aba) d = 0 = F(0)`, because `aba = a`.

This is the argument of Doucha and Gismatullin, written out. Their convention for `T_c` reverses products, so the roles of
`T_a` and `T_b` are exchanged there.
