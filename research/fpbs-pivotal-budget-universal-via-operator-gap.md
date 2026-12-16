---
rg: 2
id: fpbs-pivotal-budget-universal-via-operator-gap
kind: route
title: "The critical l2 gap bounds the number of pivotal edges, uniformly in the distance"
target: fpbs-pivotal-budget-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-l2-gap-cayley-graphs-satisfy-pivotal-kernels
---

Let `G` be a nonamenable Cayley graph. By `fpbs-operator-threshold-exceeds-pc` we have `p_c < p_(2->2)`. So `fpbs-l2-gap-cayley-graphs-satisfy-pivotal-kernels` applies to `G`: for a fixed `p0` in `(p_c, p_(2->2))` the conditional expected
number of pivotal edges is at most `C_0 = 2d ||T_(p0)||^2` for all `n >= 1`, all `R >= n` and all `p <= p0`. This is stronger than the claim, which allows the bound `C n`.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.
