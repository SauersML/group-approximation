---
rg: 2
id: free-lattice-clean-stable-range-proof
kind: route
title: "Use interior columns to absorb the boundary of each finite tile"
target: free-lattice-clean-stable-range
requires: []
artifacts:
  - research/artifacts/total-collapse/surplus69b-review.md
  - research/artifacts/total-collapse/unit69-audit.md
  - research/artifacts/total-collapse/surplus69-check.md
  - research/artifacts/total-collapse/clean69b-audit.md
  - research/artifacts/total-collapse/clean69-review.md
---

The proofs of rank one and cleanness are independent. Use the clopen Voronoi partitions in surplus69b-review and clean69b-audit. Boundary size grows one dimension slower than the number of disjoint interior hits of any nonempty clopen set. For a unimodular pair a,b with b nonzero, reserve enough columns in the interior image of b for both boundary input spaces. Complete the boundary surjection using its section from the original global right inverse; unit69-audit checks both compositions and b=0. Without minimality retain two input blocks and all output rows as in surplus69-check. For cleanness handle idempotents separately. Otherwise use separated deep nonzero columns of a²−a to prescribe the inverse of the corrected tile operator on its boundary. Extend the partial projection one vector at a time, avoiding just two proper subspaces even in characteristic two. The omitted arrows then give a square-zero correction. The exchange formula is in clean69-review, step 6; the alternate cancellation route there is not needed.
