---
rg: 2
id: almost-finite-arrow-stable-rank-proof
kind: route
title: "Choose the hitting bisections before requesting the finite subgroupoid"
target: almost-finite-arrow-stable-rank
requires: ["free-lattice-clean-stable-range"]
artifacts:
  - research/artifacts/total-collapse/tiling70-audit.md
  - research/artifacts/total-collapse/gaudit70.md
---

See tiling70-audit for the proof and gaudit70 for an independent check. Split H by finitely many clopen patterns, using its principality only inside each finite chart. In a minimal system the finite bisections taking every unit to a nonzero coefficient region can be included in the compact test before choosing H. Greedy disjoint selection then supplies sufficiently many interior columns in each tile separately. Apply the finite-dimensional clean and boundary completion calculations from [[free-lattice-clean-stable-range]] with these columns. For stable range two keep all output arrows, even with repeated ranges. Replacing counts of arrows by counts of ranges in a nonprincipal groupoid fails already for a one-unit Laurent example.
