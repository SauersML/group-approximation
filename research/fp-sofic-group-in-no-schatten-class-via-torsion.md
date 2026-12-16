---
rg: 2
id: fp-sofic-group-in-no-schatten-class-via-torsion
kind: route
title: A torsion element invisible in operator norm is invisible in every Schatten norm
target: fp-sofic-group-in-no-schatten-class
requires:
  - finitely-presented-sofic-non-mf
  - literal-group-fails-mf-conventions
  - schatten-classes-nest-modulo-nilpotent-kernels
---

By `finitely-presented-sofic-non-mf` the group `E` is finitely presented and sofic. By `literal-group-fails-mf-conventions` it has a nontrivial
central involution `w` that every homomorphism to the unitary group of a norm matrix corona sends to `1`. An operator-norm asymptotic homomorphism of
`E` induces such a homomorphism, along every subsequence, so it kills `w`. By item 5 of `schatten-classes-nest-modulo-nilpotent-kernels`, applied to `h = w`,
every `S_q`-asymptotic homomorphism kills `w`, and `E` lies in no `F_q`.
