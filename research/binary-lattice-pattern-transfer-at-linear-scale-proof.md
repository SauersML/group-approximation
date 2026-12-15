---
rg: 2
id: binary-lattice-pattern-transfer-at-linear-scale-proof
kind: route
title: "Count shifted projections, then cover a box by smaller boxes witnessed on one column"
target: binary-lattice-pattern-transfer-at-linear-scale
requires: ["binary-lattice-pattern-column-locality"]
artifacts:
  - research/artifacts/total-collapse/locality78.md
  - research/artifacts/total-collapse/entropy78-review.md
  - research/artifacts/total-collapse/end78-review.md
---

Use locality78 and both reviews. The dimension bound counts the formal translation degrees. To stay at fixed linear scale, subdivide into boxes of radius about A n divided by L^(1−1/d). Every subpattern survives on the original witnessing column, so all lists are read on the same target patch. Count combinations before choosing A large. The limitation of using short tours alone is recorded in entropy78-review.
