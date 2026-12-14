---
rg: 2
id: two-tapes-sparse-partitions-proof
kind: route
title: "Use partial injections and a return to an unsplit cell"
target: two-tapes-sparse-partitions
requires: ["two-tapes-exponential-hs-profile"]
artifacts:
  - research/artifacts/two-tapes-branches/sofic-junction.md
---

Use the bounded-input smoothing inequality in the proof of the HS profile, with the internal depth chosen large. Two disjoint threshold ramps preserve a small error class of partial maps. Domain and agreement sets have small boundary. If a large low-boundary cell does not split, its near return under the transporter forces a doubling of the finite set of agreement classes. Iterate. This does not decide soficity or give uniformly bounded piece sizes.
