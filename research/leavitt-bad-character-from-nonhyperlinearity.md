---
rg: 2
id: leavitt-bad-character-from-nonhyperlinearity
kind: route
title: The regular character of a nonhyperlinear group is not Connes embeddable
target: binary-leavitt-nonembeddable-character
requires: [binary-leavitt-unit-group-is-not-hyperlinear]
---

Let `H = L_(F_2)(1,2)^x` and let `chi` be the regular character, `chi(g) = 0` for `g != 1`. Its GNS algebra is `L(H)`. If `L(H)` embedded trace-preservingly in a tracial matrix ultraproduct
`M`, then `H` would embed in `U(M)`, because distinct group elements have distance `sqrt(2)` in `L(H)`. So `H` would be hyperlinear, contrary to
`binary-leavitt-unit-group-is-not-hyperlinear`. Hence `chi` is a character whose GNS algebra is not Connes embeddable. QED
