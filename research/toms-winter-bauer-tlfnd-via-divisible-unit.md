---
rg: 2
id: toms-winter-bauer-tlfnd-via-divisible-unit
kind: route
title: Strict comparison would divide the unit, and on Bauer simplices with tlfnd a divided unit gives Z-stability
target: toms-winter-holds-on-bauer-tlfnd-locus
requires: [toms-winter-bauer-tlfnd-iff-tracially-divisible-unit, strict-comparison-forces-tracially-divisible-unit]
artifacts:
  - research/artifacts/ex-toms-winter-bauer-divisible-unit-part2-2026-09-12.md
---

Let `A` be unital, simple, separable, nuclear and non-elementary, with Bauer
`T(A)`, tlfnd and strict comparison.

1. `strict-comparison-forces-tracially-divisible-unit` gives tracially
   large order zero maps `M_N → A` for every `N`. That is condition (e) of
   `toms-winter-bauer-tlfnd-iff-tracially-divisible-unit`.
2. That theorem turns (e) into `A ≅ A ⊗ Z`.

When this route was written, step 1 was the only open input. It is now established by
`tracially-divisible-unit-from-unital-toms-winter`. It also follows from a theorem of Thiel without the Toms–Winter
theorem (`tracially-divisible-unit-from-rank-density`). With that input, this route proves the target independently of
`stw18-unital-toms-winter`.
