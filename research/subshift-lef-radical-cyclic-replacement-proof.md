---
rg: 2
id: subshift-lef-radical-cyclic-replacement-proof
kind: route
title: "Lift each factor idempotent and force all scalar ratios to agree by connected windows"
target: subshift-lef-radical-cyclic-replacement
requires: ["subshift-lef-squared-cyclic-cover", "semilocal-steinberg-groups-have-central-k2"]
artifacts:
  - research/artifacts/total-collapse/near-lossless-cycles.md
  - research/artifacts/total-collapse/radical-audit.md
  - research/artifacts/total-collapse/cycle-equivalence.md
  - research/artifacts/total-collapse/shadow-quantitative.md
  - research/artifacts/total-collapse/weighted-audit.md
  - research/artifacts/total-collapse/shadow-check.md
  - research/artifacts/total-collapse/shadow-final-audit.md
  - research/artifacts/total-collapse/lef-cylinders.md
  - research/artifacts/total-collapse/lef-final-audit.md
  - research/artifacts/total-collapse/cycle-cost.md
  - research/artifacts/total-collapse/cycle-sharp-audit.md
---

The mark-generated subgroup modulo its solvable radical retains every simple ring factor projectively: a lost factor would send the perfect subgroup on a lifted idempotent into the solvable radical, killing an injective root. Retained factors have dimension at least n/2, so the order formula yields the constant 9. For a projective replacement use independent projectivization: the nonzero coefficient arrays of two lifts at each common window determine a unique scalar, propagated through adjacent windows by strong connectivity. This sharpens the conservative common-scalar construction. The optional nonprojective exact-order variant in radical-audit uses an extra classical multiplier input and is not needed for this claim.
