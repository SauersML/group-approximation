---
rg: 2
id: subshift-lef-simple-cost-gap-proof
kind: route
title: "Separate the cost of one long tour from the cost of several cycles at a common scale"
target: subshift-lef-simple-cost-gap
requires: ["subshift-lef-squared-cyclic-cover", "subshift-lef-generated-simple-tour", "subshift-cyclic-cover-sharp-envelope", "subshift-lef-radical-cyclic-replacement"]
artifacts:
  - research/artifacts/total-collapse/simple-cycle-gap.md
  - research/artifacts/total-collapse/tour-gap-audit.md
  - research/artifacts/total-collapse/cycle-cost.md
  - research/artifacts/total-collapse/cycle-sharp-audit.md
  - research/artifacts/total-collapse/near-lossless-cycles.md
  - research/artifacts/total-collapse/radical-audit.md
---

On the packet examples each of K possibilities needs a visit at a forced phase with spacing P. The minimum one-tour length is KP while the minimum squared list cost is K P² throughout the indicated plateau; the reverse inequalities follow by concatenating the packets or repeating them separately. This plateau absorbs every fixed dilation eventually. Use the two model comparisons and the fractional path bound for minimum total circulation. The audits also give a sharp general ratio bound after dilation. No assertion about the cost of an arbitrary ambient simple overgroup without the generation requirement.
