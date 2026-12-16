---
rg: 2
id: fpbs-sphere-rate-below-arccosh-via-right-continuity
kind: route
title: "The rate tends to zero at p_c, and the bound is positive"
target: fpbs-sphere-two-point-rate-below-arccosh-universal
requires:
  - fpbs-sphere-two-point-rate-right-continuous-universal
---

Let `G` be a nonamenable Cayley graph. By `fpbs-sphere-two-point-rate-right-continuous-universal` the rate `g(p) = limsup_r (1/r) log E_p|K_o ∩ S_r|` tends to 0 as `p` decreases to `p_c`. Since `G` is nonamenable, `rho < 1`, so `arccosh(1/rho) > 0`.
Hence `g(p) < arccosh(1/rho)` for every `p > p_c` that is close enough to `p_c`.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.
