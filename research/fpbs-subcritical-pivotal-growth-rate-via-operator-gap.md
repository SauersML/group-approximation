---
rg: 2
id: fpbs-subcritical-pivotal-growth-rate-via-operator-gap
kind: route
title: "The critical l2 gap makes the pivotal growth rate zero"
target: fpbs-universal-subcritical-pivotal-growth-rate
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-l2-gap-cayley-graphs-satisfy-pivotal-kernels
---

Let `G` be a nonamenable Cayley graph. By `fpbs-operator-threshold-exceeds-pc` we have `p_c < p_(2->2)`. Fix `p0` in between. By `fpbs-l2-gap-cayley-graphs-satisfy-pivotal-kernels` there is a constant `C_0` with `L_n(p0) <= C_0/n` for all `n`.
So the limit superior of `log(1 + L_n(p0))/n` is 0. Since `G` is nonamenable, `rho < 1` and `(-log rho)/2 > 0`.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.
