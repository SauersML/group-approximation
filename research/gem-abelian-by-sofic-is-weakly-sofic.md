---
rg: 2
id: gem-abelian-by-sofic-is-weakly-sofic
kind: claim
title: A group with an abelian normal subgroup and sofic quotient is weakly sofic, by an elementary count of footprints on a finite graph
distinct_from:
  residually-solvable-by-weakly-sofic-is-weakly-sofic: that is more general in the kernel and in the quotient; this is the special case of an abelian kernel and a sofic quotient, stated separately for its short self-contained proof.
---

**Statement.** Let `A` be an abelian normal subgroup of a group `E` such that `E/A` is sofic. Then `E` is weakly sofic. In particular every central extension of a sofic group is weakly sofic.

This is a special case of `residually-solvable-by-weakly-sofic-is-weakly-sofic`, not a new result. The page exists for the proof, which uses only finite graphs and the
Glebsky--Rivera criterion: no profinite group rings and no theorem about finite simple groups.

**The picture.** Walk on a finite graph that looks like the Cayley graph of `E/A` around most points, and record how often you crossed each edge. A relator of `E` is a closed walk, and its record is a small footprint. A
product of conjugates of relators is a sum of such footprints at different places. The footprint of an element that does not die cannot be a sum of the others: footprints that lie far away do not touch it, and those nearby can
be read in the true Cayley graph.
