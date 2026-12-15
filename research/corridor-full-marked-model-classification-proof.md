---
rg: 2
id: corridor-full-marked-model-classification-proof
kind: route
title: "Force a marker in every factor and localize short central errors at a cut"
target: corridor-full-marked-model-classification
requires: ["corridor-exact-lef-plateaus", "corridor-minimum-marked-models", "subshift-lef-radical-cyclic-replacement", "semilocal-steinberg-groups-have-central-k2", "laurent-unstable-k2-splits-by-tame-symbol", "quillen-k-theory-of-finite-fields"]
artifacts:
  - research/artifacts/total-collapse/packet66.md
  - research/artifacts/total-collapse/gap66-review.md
  - research/artifacts/total-collapse/gap66-final.md
  - research/artifacts/total-collapse/universal66-audit.md
  - research/artifacts/total-collapse/laurent66-check.md
---

See packet66 for the proof order. The nested base identities of gap66-review rule out discarded factors without an order bound. Forbidden idempotents vanish before reduction. The phase corner then recovers the marked algebra. The radical-layer extraction in universal66-audit forces a central kernel. Use laurent66-check for the converse in Steinberg covers, including the change of basis: specialization of a formal Laurent wrap to a finite order unit kills the symbol kernel. The alternative truncated-ring argument is not needed. Central quotients share a quotient by the center, not necessarily an isoclinism.
