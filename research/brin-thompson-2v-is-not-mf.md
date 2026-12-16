---
rg: 2
id: brin-thompson-2v-is-not-mf
kind: claim
title: "Ordinary Brin 2V has linear collapse of operator norm approximate representations"
artifacts:
  - research/artifacts/two-tapes-non-mf.md
---

Every sufficiently accurate unitary model of a fixed finite presentation is linearly close to trivial in operator norm uniformly over dimension. In particular every homomorphism to a norm matrix corona is trivial. Research proof, not a claim of Lean verification or nonhyperlinearity.

**In Lean.** That `2V` is not MF is proved in Lean by another argument, for three versions of the definition (`brinTwoV_not_isCoronaMF`, `brinTwoV_not_isSequentialMF`, `brinTwoV_not_isOperatorMF` in `GroupApproximation/TwoTapes/Main.lean`, commit 931aff432; see `brin-2v-trivial-maps-to-matrix-ideal-quotients`).
The linear bound follows from `brinTwoV_count` there, with the threshold equal to the largest error; that line is not in Lean.
