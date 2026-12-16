---
rg: 2
id: brin-2v-tracial-collapse
kind: claim
title: "Proposed dimension-free linear tracial collapse for ordinary Brin 2V"
artifacts:
  - research/artifacts/two-tapes-choi-game.md
---

Research proof for independent scrutiny. On every unitary tuple the largest generator distance from identity in normalized HS is bounded by a presentation constant times the maximum relator error. This would exclude hyperlinearity. No formal verification of this text is claimed.

**In Lean.** That `2V` is not hyperlinear is proved in Lean by another argument (`brinTwoV_not_isHyperlinear` in `GroupApproximation/TwoTapes/Main.lean`, commit 931aff432; see `brin-2v-trivial-maps-to-matrix-ideal-quotients`). The same file has an inequality between numbers of singular values at every threshold, `brinTwoV_count`, for every finite generating set of involutions.
A linear bound as above follows from it by integrating over the threshold; that last line is not in Lean.
