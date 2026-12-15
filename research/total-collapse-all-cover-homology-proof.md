---
rg: 2
id: total-collapse-all-cover-homology-proof
kind: route
title: "Use stability of finitary permutation homology and test the relation module with distant squares"
target: total-collapse-all-cover-homology
requires: ["total-collapse-two-particle"]
artifacts:
  - research/artifacts/total-collapse/cover-lift.md
  - research/artifacts/total-collapse/cover-judge.md
---

Specialize the two-particle realization to the integers. Any finite-index subgroup contains all even finitary permutations by simplicity. Apply the stability argument in the attachment and then the cyclic quotient spectral sequence. Finite quotients kill the even subgroup. The final additive square construction kills every given finite list of relation classes but not the full relation module. Compare [[lampshuffler-groups-are-not-fp2-over-q]] and [[total-collapse-bounded-cover-homology]]; here Q is fixed across all degrees and indices, with no residual finiteness requirement on Q.
