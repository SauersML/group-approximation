---
rg: 2
id: brin-2v-has-kazhdan-t-proof
kind: route
title: "Average translated residual displacements on disjoint rectangles"
target: brin-2v-has-kazhdan-t
requires: ["two-tapes-local-energy"]
artifacts:
  - research/artifacts/two-tapes-branches/test-T.md
---

**Older variant; no review of its own.** The main proof is `two-tapes-standalone-rigidity`. The blind reviewer of that proof read this variant only for comparison and did not referee it. The case `n = 2` of `brin-all-finite-tapes-kazhdan-proof`, which has reviews, follows the same plan.

The complementary half is put in many small disjoint rectangles. A local involution reverses one displacement and nearly fixes all the others. Intrinsic costs are at most exponential in depth; exponentially good local accuracy after quadratically many steps pays them, while drift is polynomial in depth times the starting energy. Iterate the resulting single global contraction. See also kazhdan-angle.md.
