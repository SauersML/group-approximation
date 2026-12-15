---
rg: 2
id: signed-domains-uniform-free-evaluations-proof
kind: route
title: "Apply the two-sided tree comparison to the signed edge partitions"
target: signed-domains-uniform-free-evaluations
requires: ["tree-exact-edge-cb-comparison"]
artifacts:
  - research/artifacts/total-collapse/tree-free-audit.md
  - research/artifacts/total-collapse/varying-lower.md
  - research/artifacts/total-collapse/reverse-tree-judge.md
  - research/artifacts/total-collapse/tri-php-judge.md
---

Use the tree with vertices the cosets modulo G and one edge from hG to h s_i G for each abstract free generator and h. Edge stabilizers are trivial. The complementary signed domains give the projections after every amplification. Spare indices ensure eventual separation. The upper-only warning in tree-free-audit concerns its own proof; varying-lower supplies the additional argument for the reverse estimate. A single substitution need not extend boundedly on the reduced completion.
