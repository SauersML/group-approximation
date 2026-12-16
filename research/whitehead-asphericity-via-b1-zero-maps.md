---
rg: 2
id: whitehead-asphericity-via-b1-zero-maps
kind: route
title: Asphericity of subcomplexes of contractible 2-complexes gives the Whitehead conjecture by passing to the universal cover
target: whitehead-asphericity-conjecture
requires: [b1-zero-2-complexes-map-trivially-into-class-s]
---

Let `K` be a connected subcomplex of an aspherical 2-complex `L`. The universal cover `p: L~ -> L` is
contractible. Let `K~` be a component of `p^(-1)(K)`.

- `K~` is a connected subcomplex of the contractible 2-complex `L~`. By part 2 of
  `b1-zero-2-complexes-map-trivially-into-class-s`, it is aspherical and `pi_1(K~)` is locally
  indicable.
- `K~ -> K` is a covering, so `pi_2(K) = pi_2(K~) = 0`. The universal cover of `K` is simply
  connected with `H_2 = pi_2 = 0`, hence contractible. So `K` is aspherical.

The same argument shows that `ker(pi_1(K) -> pi_1(L)) = pi_1(K~)` is locally indicable. This is
Corollary C of Bartholdi, Ionin, Kuzminskiy and Mikhailov, arXiv:2612.22493v1.
