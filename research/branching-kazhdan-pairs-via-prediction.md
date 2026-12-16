---
rg: 2
id: branching-kazhdan-pairs-via-prediction
kind: route
title: "Property (T) of the pair gives the contractions with no stretching element at all"
target: branching-kazhdan-pairs-are-not-hyperlinear
requires:
  - contracting-branching-pairs-are-not-hyperlinear
---

Section 6 of `contracting-branching-pairs-from-no-rooms`: if `A` and `D` are Kazhdan, they are finitely generated, and condition (K) holds with `u = 1`, `ν = λ^n`, `ν' = λ'^n`, where `λ`, `λ'` are the uniform measures on symmetric finite generating sets that contain 1. The inclusions `D^u ≤ D` and `A^(u^(-1)) ≤ A` are trivial. So the
required claim applies to every branching pair of Kazhdan subgroups, and gives that `π(A)` and `π(D)` are abelian. The consequences in the target follow as in the other route.

This route does not use the theorem on internal commutants. It depends on `no-rooms-in-matrix-algebras`, which is not established.
