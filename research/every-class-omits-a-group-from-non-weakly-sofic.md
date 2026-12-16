---
rg: 2
id: every-class-omits-a-group-from-non-weakly-sofic
kind: route
title: A group that is not weakly sofic is outside every class except hyperlinear and MF
target: every-approximation-class-omits-a-group
requires: [non-weakly-sofic-group-exists, linear-sofic-implies-weakly-sofic-over-every-field, sofic-implies-linear-sofic-over-every-field, non-hyperlinear-group, finitely-presented-sofic-non-mf]
---

Let `H` be a countable group that is not weakly sofic.

1. `H` is not `F`-linear sofic for any field `F`, by `linear-sofic-implies-weakly-sofic-over-every-field`.
2. `H` is not sofic, by 1 and `sofic-implies-linear-sofic-over-every-field`.
3. `non-hyperlinear-group` supplies a group that is not hyperlinear, and `finitely-presented-sofic-non-mf` one that is not
   MF.
