---
rg: 2
id: gem-list-that-is-its-own-child
kind: route
title: By Brouwer some family of matrices is its own child, and then it would be later than itself
target: gem-one-group-defeats-three-imitations
requires: [gem-each-matrix-family-has-a-later-quieter-child]
---
Let `G` be the hotel group with eleven moves (countable). If `G` were MF, hyperlinear or sofic, it would have a model (short paper, Section 2). Take the maps
`X -> X'` of `gem-each-matrix-family-has-a-later-quieter-child`.

1. **The families form a nonempty compact convex set.** The matrix `1` alone, with generation 0, is a family. In terms of the forms `Q_j` the conditions "full",
   "symmetric" and "fine" are linear and closed. Add up "fine" over an orthonormal basis of the `d^2`-dimensional space of matrices:
   `sum_u 2^j(u) |u|^2 <= 100 d^2`. So the generations `>= J` have weight at most `100 d^2/2^J` in every family, and for each `j` the forms `Q_j` live in a space
   of finite dimension. This is the only place where the finite size of the matrices is used.
2. **A family that is its own child.** By Brouwer's theorem, in Schauder's form for compact convex sets in Banach spaces, there is a family `X = X'` at every
   term of the model.
3. **It is quiet.** `E(X)^2` depends only on the forms. So `E(X)^2 = E(X')^2 <= (1/2) E(X)^2 + o(1)`, and `E(X) -> 0`.
4. **It is later than itself.** The sum `sum_{u, v in X} sgn(j(u) - j(v)) |(sigma u) v|^2` is `0`: since `sigma` is sent to a self-adjoint unitary,
   `|(sigma u) v| = |u (sigma v)| = |(sigma v*) u*|`, so `(u,v)` and `(v*,u*)` have the same weight and opposite signs. The sum is linear in the forms of the first
   list, so there `X` may be replaced by `X'`. By 3 and the third property of the child it is at least `1/40`. Contradiction.

**Which walls it passes.** In infinite matrices with a trace everything is true except 1: the weights can escape to infinite generations. A single number that
grows by a fixed amount with every child cannot exist, and none is used: the comparison is a fair draw.
