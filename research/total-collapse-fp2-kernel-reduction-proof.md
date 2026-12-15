---
rg: 2
id: total-collapse-fp2-kernel-reduction-proof
kind: route
title: "Lift relation-module generators from actual null words and use the diagonal image"
target: total-collapse-fp2-kernel-reduction
requires: ["hyperlinear-residual-restricts-along-amenable-quotients", "fp2-iff-quotient-of-fp-group-by-perfect-normal-subgroup", "amenable-implies-operator-mf"]
artifacts:
  - research/artifacts/total-collapse/quotient-homology.md
  - research/artifacts/total-collapse/quotient-homology-review.md
---

Necessity: residual restriction gives intrinsic collapse of N=Res_hyp(G), hence N is perfect. For a finite-rank free group F mapping onto G and then Q, write S and R for the respective kernels. Then R=S[R,R]. The FP₂ relation module criterion gives finitely many elements of S generating R_ab over ZQ. Divide F by their normal closure: the remaining kernel P is perfect and maps onto N. Compose with a faithful corona embedding of G. Conversely take the joint image in the corona and Q; it is weak MF by amenability and finite direct products. Its kernel over Q is the invisible subgroup ρ(P), necessarily the full residual since Q is hyperlinear. The perfect-kernel criterion gives FP₂. Neither implication settles existence.
