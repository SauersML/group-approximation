---
rg: 2
id: two-tapes-hs-via-thresholds
kind: route
title: "Recover linear normalized-HS collapse without tensor amplification"
target: brin-2v-tracial-collapse
requires: ["two-tapes-threshold-collapse"]
artifacts:
  - research/artifacts/two-tapes-branches/unify-rank.md
---

**Superseded on 2026-12-15 by `brin-2v-tracial-collapse-proof`.** That route has a blind review by an AI agent; this one has only internal checks. The implication below is right, but it must not be combined with the route `total-collapse-two-tapes-application` to its premise: that route uses `brin-2v-tracial-collapse` itself, so the argument would go in a circle. The other two routes to the premise start from `two-tapes-switch-test`, which does not use it; they have no independent review. The claim `two-tapes-threshold-collapse` is not superseded: it is stronger, and covers rank and every unitarily invariant norm.

Apply the threshold estimate to normalized Hilbert–Schmidt norm, or integrate the counting functions against twice the threshold. The sum over the fixed relators is bounded by their number times the maximum.
