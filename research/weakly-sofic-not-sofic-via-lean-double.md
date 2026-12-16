---
rg: 2
id: weakly-sofic-not-sofic-via-lean-double
kind: route
title: Apply Glebsky's permanence theorem to the fold map of the explicit double whose nonsoficity is proved in Lean
target: weakly-sofic-not-sofic
requires: [explicit-double-over-f2-is-nonsofic-in-lean]
---

Let `D = G *_Gamma G` be the double of `explicit-double-over-f2-is-nonsofic-in-lean`. It is not sofic, and `G` is residually finite.

Let `f: D -> G` be the homomorphism that is the identity on both copies of `G`, and `H` its kernel. The map `f` is injective on each copy of `G`. So `H` meets every conjugate of the two copies trivially, which means that `H` acts freely on the Bass--Serre tree of the amalgam. Therefore `H` is a free group. Free groups are residually finite, hence sofic, hence weakly sofic.

Glebsky, *Extensions of a residually finite group by a weakly sofic group are weakly sofic*, Rev. Mat. Iberoam. 39 (2023), 1097--1104, Theorem 1.1: if a normal subgroup `H` of `K` is weakly sofic and `K/H` is residually finite, then `K` is weakly sofic. With `K = D` and `D/H = G` this shows that `D` is weakly sofic.

This route does not use the preprint of Kun and Thom.
