---
rg: 2
id: fpbs-tree-projected-sphere-bubble-via-operator-gap
kind: route
title: "The bubble condition is equivalent to the critical l2 gap, which holds"
target: fpbs-tree-projected-critical-sphere-bubble-below-one
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-tree-projected-sphere-bubble-l2-equivalence
---

`Gamma` maps onto a free group of rank `n >= 2`, so it is not amenable, and `fpbs-operator-threshold-exceeds-pc` gives `p_c < p_(2->2)` on `Cay(Gamma, S)`. By `fpbs-tree-projected-sphere-bubble-l2-equivalence` this is equivalent to `b_R(p_c) < 1` for some `R >= 1`.
The radius `R` is not computed.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.
