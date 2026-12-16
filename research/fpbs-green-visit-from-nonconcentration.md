---
rg: 2
id: fpbs-green-visit-from-nonconcentration
kind: route
title: Exponential decay of walk-averaged connectivity makes the visit count summable
target: fpbs-green-visit-criterion-universal
requires:
  - fpbs-pivotal-nonconcentration-universal
  - fpbs-green-visit-kernel-ordering
artifacts:
  - research/artifacts/fpbs/docs/green-visit-kernel-2026-09-17.md
---

A conditional route. Its hypothesis NC was open when this was written; it now follows from OpenAI's theorem of 24 September 2026 (`fpbs-pivotal-nonconcentration-universal`). NC gives some `eps>0` with
`A_L(c+eps)<infinity` (ordering item (e)), and `A_S=A_L/2`. PB, IS and the l2
gap all imply NC or GB, so each of them also reaches this node.
