---
rg: 2
id: subshift-shadows-by-spare-coordinates
kind: route
title: "Move partial summands into spare coordinates and reassemble the marked roots"
target: subshift-group-finite-simple-shadows-are-ring-models
requires: ["steinberg-groups-of-fp-rings-are-fp-in-rank-five", "semilocal-steinberg-groups-have-central-k2"]
artifacts:
  - research/artifacts/total-collapse/shadow-parking.md
  - research/artifacts/total-collapse/shadow-check.md
  - research/artifacts/total-collapse/shadow-final-audit.md
---

Use shadow-check for the two-spare proof and shadow-parking for notation and an alternative permutation proof. Cut return towers into heights 15 and 16; reserving one of each requires original height at least 241. Transfer a finite Steinberg presentation only on the 45 regular coordinates. Its image need not be simple. Transfer finitely many coordinate swaps with square one and fixed complement relations. A common placement for at most four labels proves each identity. Comparing placements by a commutator with two fresh coordinates keeps all variable coefficients inside the regular corner. Reassemble the three large blocks and restrict to the image ring of the original free algebra. Centrality over this finite ring and reduction modulo its radical give one projective special linear factor with the desired marking. The last audit checks both surjectivity arguments. Compare [[el-rank-four-finite-simple-shadows-are-ring-models]], which alone does not handle rank three.
