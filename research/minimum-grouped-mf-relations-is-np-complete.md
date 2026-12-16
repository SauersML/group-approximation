---
rg: 2
id: minimum-grouped-mf-relations-is-np-complete
kind: claim
title: Selecting at most k designated commuting involution relations to force MF vanishing is NP-complete across LEF seam groups
root: true
distinct_from:
  monotone-mf-implications-use-commuting-involution-relators: that realizes Boolean implications; this proves uniform optimization hardness with a size-preserving vertex-cover reduction and polynomial expanded word length.
artifacts:
  - research/artifacts/pestov91-optimal-mf-certificates-2026-09-13.md
---

The graph-certified grouped-relation problem is NP-complete even for
LEF Kazhdan sources with three torsion generators, independent commuting
involution inputs and output, and a return network made of internally
disjoint paths of length two. Inputs contain the graph and edge-group
description; expanded words can be supplied in polynomial size.
Every ordinary input quotient keeps the output nontrivial.

**Approximation (2026-12-16).** The least number of relations is also NP-hard to approximate
within every fixed factor below 2. The reduction makes it equal to the vertex cover number of
the given graph, and for vertex cover this is a theorem of OpenAI:
`vertex-cover-is-np-hard-below-factor-two`.
