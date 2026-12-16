---
rg: 2
id: thompson-monoid-left-right-nuclearity-proof
kind: route
title: "The right algebra is O_infinity; the left algebra maps onto the reduced group algebra of F; an amenable group containing the monoid would contain F"
target: thompson-monoid-left-not-nuclear-right-nuclear
requires: [thompson-monoid-right-regular-algebra-is-o-infinity, thompson-f-is-not-amenable]
---

Any two elements of `P` have a common right multiple, by the relations `x_n x_k = x_k x_{n+1}`. So `P` is left reversible, and `F` is its group of right fractions, `F = P P^-1`.

1. `C*_rho(P) = O_infinity` is nuclear by `thompson-monoid-right-regular-algebra-is-o-infinity`. As `P` is left reversible, the boundary quotient of `C*_lambda(P)` is the reduced group C*-algebra of `F` (Li, *Semigroup C*-algebras*, arXiv:1707.05940, Sections 7 and 11, where this is said for `P`). Quotients of nuclear
C*-algebras are nuclear, and the reduced C*-algebra of a discrete group is nuclear only if the group is amenable (Lance). As `F` is not amenable (`thompson-f-is-not-amenable`), `C*_lambda(P)` is not nuclear.

2. `Q` embeds into the opposite group of `F`, which is isomorphic to `F`. By definition `C*_lambda(Q) = C*_rho(P)`, which is nuclear. Suppose that `Q` embeds into an amenable group. Taking opposites, `P` embeds into an amenable group `H`. For `p, q` in `P` there are `a, b` in `P` with `pa = qb`, so
`p^-1 q = a b^-1` in `H`. Hence `P P^-1` is a subgroup of `H`. It is a group of right fractions of `P`, and such a group is unique up to isomorphism (Ore), so it is isomorphic to `F`. Subgroups of amenable groups are amenable, so `F` would be amenable, a contradiction. QED
