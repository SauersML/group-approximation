---
rg: 2
id: noetherian-torsion-groups-have-simple-sections-proof
kind: route
title: Proof that an infinite torsion group with Noetherian group algebra has a simple section with finite centralizers, by choosing the smallest Krull dimension
target: noetherian-torsion-groups-have-simple-sections
requires: []
---
The complete proof is on the page of the claim, `noetherian-torsion-groups-have-simple-sections`, under "Proof". In short:

1. Among the infinite sections take those whose group algebra has the smallest Krull dimension, an ordinal, and among these one whose largest finite subgroup is smallest.
2. An element with an infinite centralizer could be divided out there, and the finite subgroups would become smaller. So all centralizers are finite.
3. By Shunkov's theorem there is no element of order 2. By the restricted Burnside problem some subgroup of finite index has no proper subgroup of finite index.
4. A proper quotient of a prime Noetherian group algebra has smaller Krull dimension. So by the choice that subgroup has no infinite proper quotient, and it is simple.

The proof uses statement (A) under Attempt 2 of `noetherian-group-rings-come-from-polycyclic-groups`, which rests on a theorem of P. Linnell, W. Lück and R. Sauer (https://arxiv.org/abs/1003.0434, Theorem 3.4).
