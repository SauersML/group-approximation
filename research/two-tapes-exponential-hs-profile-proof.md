---
rg: 2
id: two-tapes-exponential-hs-profile-proof
kind: route
title: "Encode fresh readable bits using bounded matrix contractions"
target: two-tapes-exponential-hs-profile
requires: ["two-tapes-linear-diagonal"]
artifacts:
  - research/artifacts/two-tapes-branches/positive-dimension.md
  - research/artifacts/two-tapes-non-mf.md
---

Use the cheap diagonal and smooth with a fixed lazy-walk polynomial to contract displacement while preserving the matrix operator unit ball. Multiply on the left by a distinguished three-cycle or the identity before translating back. Entropy grows for order 1/δ² steps: trace losses cost entropy relative to the path span, not the unknown ambient dimension. The artifact gives the estimates and explains why the argument stops. Research proof, not formal verification.

The internal group, its copies, the diagonal words, the three-cycle and the element `t` are those of section 1 of [two-tapes-non-mf.md](artifacts/two-tapes-non-mf.md). The main theorem of that note is not used.
