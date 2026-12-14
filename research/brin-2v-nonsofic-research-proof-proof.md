---
rg: 2
id: brin-2v-nonsofic-research-proof-proof
kind: route
title: "A finite atom-size game forces prediction of a fresh bit"
target: brin-2v-nonsofic-research-proof
requires: ["two-tapes-partition-contraction", "two-tapes-fresh-probes"]
artifacts:
  - research/artifacts/two-tapes-atom-game.md
---

Use the opposite contractions twice around each sibling comparison to keep identical boundary budgets. Minimax selects a side winning the atom-size comparison against every opposite partition. Three independent competitors each compare against the joint of the others and a probe. Near equality forces their mutual prediction and prediction of every fixed probe, contradicting freshness. See the consolidated manuscript and race-check.md. This is a research construction, not Lean or external verification.
