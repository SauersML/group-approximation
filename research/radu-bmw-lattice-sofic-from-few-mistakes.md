---
rg: 2
id: radu-bmw-lattice-sofic-from-few-mistakes
kind: route
title: Almost common covers with a product of two graphs make Radu's lattice sofic
target: radu-bmw-lattice-sofic
requires:
  - leighton-with-few-mistakes-for-square-complexes
  - almost-common-covers-transfer-soficity
  - radu-bmw-lattice-embeds-in-titz-witzel-kernel
---

Conditional route. Radu's group `Gamma_R` acts simply transitively on the vertices of `T_3 x T_3`. It has a torsion-free subgroup `Gamma^+` of index 4 that acts freely and preserves the colours of the vertices of both trees (Caprace, https://arxiv.org/abs/1709.05949v3, Proposition 4.2(v)). So `X = Gamma^+\(T_3 x T_3)` is a finite square complex
with 4 vertices and 9 squares. Let `Y` be the product of two copies of the graph with two vertices and three edges between them. It also has 4 vertices and 9 squares, and the same universal cover. By the first required claim `X ~ Y`. The group of `Y` is a product of two free groups, hence residually finite and sofic. By item 2 of
`almost-common-covers-transfer-soficity`, `Gamma^+` is sofic. A group with a sofic subgroup of finite index is sofic. QED

Only the case of this `X` and this `Y` is used.
