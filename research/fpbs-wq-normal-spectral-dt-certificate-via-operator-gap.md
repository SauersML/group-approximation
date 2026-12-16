---
rg: 2
id: fpbs-wq-normal-spectral-dt-certificate-via-operator-gap
kind: route
title: "The certificate exists exactly when the critical l2 gap holds"
target: fpbs-wq-normal-class-critical-spectral-dt-certificate
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-spectral-dt-threshold-equals-l2-threshold
---

`Gamma` is nonamenable, so `fpbs-operator-threshold-exceeds-pc` gives `p_c < p_(2->2)` on `Cay(Gamma, D)`. By `fpbs-spectral-dt-threshold-equals-l2-threshold`, item 3, this is equivalent to the existence of a finite set `S` containing `o` with `sp(rho(nu_(S,p_c))) < 1`; one can take a ball.
The infinite amenable wq-normal subgroup is not used. The radius of the ball is not computed.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.
