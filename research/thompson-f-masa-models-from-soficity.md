---
rg: 2
id: thompson-f-masa-models-from-soficity
kind: route
title: "Permutation matrices normalize the diagonal exactly"
target: thompson-f-hyperlinear-models-normalize-a-full-masa
requires:
  - thompson-f-is-sofic
---

`F` is sofic (`thompson-f-is-sofic`). For a finite window `W` and `epsilon > 0` take permutations `p_g` of a finite set, for `g` in `W`, that are multiplicative on a fraction at least
`1 - epsilon^2/2` of the points and for which `p_g`, `g != e`, fixes a fraction less than `epsilon`. Let `U_g` be the permutation matrices. Then
`||U_g U_h - U_(gh)||_2` is the square root of twice the fraction of points where `p_g p_h` and `p_(gh)` differ, so at most `epsilon`, and `tr U_g` is the fraction of fixed points. Permutation
matrices normalize the diagonal matrices, so the normalizer defect is 0. Apply this with a slightly smaller `epsilon`.
