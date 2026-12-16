---
rg: 2
id: bridson-wilton-finite-quotient-dichotomy-citation
kind: route
title: "Import Theorem 9.6 of Bridson and Wilton"
target: bridson-wilton-hyperbolic-finite-quotient-dichotomy
requires: []
---

**By citation.** M. R. Bridson and H. Wilton, *The triviality problem for profinite completions*, Invent. Math. 202 (2015), 839--874, refereed. Read in the TeX source of https://arxiv.org/abs/1401.2273 on
2026-12-15, Section 9 only. Theorem 9.6, verbatim:

> The following statements are equivalent. (1) Every non-trivial (torsion-free) hyperbolic group has a proper subgroup of finite index. (2) There is an algorithm that, given a finite presentation of a
> (torsion-free) hyperbolic group, will determine whether or not the profinite completion of that group is trivial.

**Their proof, in short.** If (1) holds, then (2) only asks whether a hyperbolic group is trivial, which an algorithm can decide. Conversely let `H` be a nontrivial (torsion-free) hyperbolic group with no nontrivial finite
quotient. It is non-elementary, because elementary groups are residually finite. Their Theorem B gives a sequence of finitely presented (torsion-free) groups `G_i` for which no algorithm decides whether the profinite completion is trivial. The Rips construction of Belegradek and Osin can be made
algorithmic (Theorem 9.1 of Bridson and Wilton: a blind search, since hyperbolic groups can be enumerated). It gives hyperbolic groups `D_i`, torsion-free if `H` is, that map onto `G_i` with kernel a quotient of `H`. So `D_i` and `G_i` have the same finite quotients.
