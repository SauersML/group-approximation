---
rg: 2
id: two-tapes-dual-cooling-proof
kind: route
title: "Cool the copied bits and pull back their side information in the opposite direction"
target: two-tapes-dual-cooling
requires: ["two-tapes-sparse-partitions", "two-tapes-linear-diagonal"]
artifacts:
  - research/artifacts/two-tapes-branches/recursive-transport.md
---

Pointwise simplex-valued smoothing gives a boundary budget independent of label alphabet. Complementing first-tape bits conjugates the shrinking map to its inverse. This lets one cool the side partition pulled back through one chart, including the other chart’s bit string. Localizing an ambient displacement or repairing cells supplies the first conditional bit. The entropy chain rule then doubles the string with O(u) rate cost per level plus a summable binary entropy term. See §§1–2; §§3–4 preserve a weaker route, a commuting square and failed upgrades. Research argument, not formal verification.
