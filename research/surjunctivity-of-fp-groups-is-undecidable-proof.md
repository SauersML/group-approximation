---
rg: 2
id: surjunctivity-of-fp-groups-is-undecidable-proof
kind: route
title: Gottschalk's conjecture is false, so the second side of the recognition dichotomy holds
target: surjunctivity-of-fp-groups-is-undecidable
requires:
  - some-group-is-not-surjunctive
  - surjunctivity-recognition-dichotomy
---
The second premise proves that exactly one of two sides holds, and that side (B) holds when some group is not surjunctive. The
first premise says that some group is not surjunctive. So (B) holds. Item 1 is (B3), item 2 is the part of (B3) that says that
`NONSURJ_fp` is not in `Sigma^0_1`, and item 3 is (B2).
