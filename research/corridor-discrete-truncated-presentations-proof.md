---
rg: 2
id: corridor-discrete-truncated-presentations-proof
kind: route
title: "Transfer the marker partition before taking any finite quotient and read one Laurent symbol from one weighted edge"
target: corridor-discrete-truncated-presentations
requires: ["paired-corridor-common-odometer", "paired-corridor-cost-order", "steinberg-groups-of-fp-rings-are-fp-in-rank-five", "subshift-lef-squared-cyclic-cover", "laurent-unstable-k2-splits-by-tame-symbol", "quillen-k-theory-of-finite-fields", "subshift-elementary-group-is-simple-modulo-centre"]
artifacts:
  - research/artifacts/total-collapse/discrete67.md
  - research/artifacts/total-collapse/infinite67-review.md
  - research/artifacts/total-collapse/refine67-review.md
  - research/artifacts/total-collapse/symbol67-review.md
  - research/artifacts/total-collapse/free67-check.md
---

Use discrete67 and free67-check. Fixed charts transfer without finiteness; a marker in each nonzero n-product now follows from the telescoped base equalities. Short legal four-unit strings exclude all possible small periods. Phase and choice projections give a matrix corner, allowing zero choices. The elementary block refinement in refine67-review needs no stable rank. The formal wrap obstruction is a single bounded torus commutator for each field unit, not a power indexed by the clock. Carry its kernel through the midpoint change by inverse gauge and use the half-word support calculation. This yields ordinary normal generation, unlike the finite-only argument in [[corridor-profinite-relation-gaps]]. The last homology observation in free67-check is ancillary and not required here.
