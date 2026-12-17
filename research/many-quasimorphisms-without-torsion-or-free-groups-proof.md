---
rg: 2
id: many-quasimorphisms-without-torsion-or-free-groups-proof
kind: route
title: "Proof: the cover F/R' turns every bounded class of degree 2 into a quasimorphism"
target: many-quasimorphisms-without-torsion-or-free-groups
requires:
  - torsion-comes-off-for-free
  - torsion-group-with-large-second-bounded-cohomology
---

Let `G` be the finitely generated infinite torsion group of `torsion-group-with-large-second-bounded-cohomology`: `H_b^2(G; R)` has infinite dimension. Let `F` be a free group of finite rank at least 2, `F/R = G`, and `M = F/R'`.

**1.** `M` is torsion-free (Higman). The kernel `R/R'` of `M -> G` is abelian. A free subgroup of rank 2 would meet it in an abelian normal subgroup of the free group, that is, in 1, and would embed in the torsion group `G`.

**2.** By line 4 of the table in `torsion-comes-off-for-free` and its proof, the space of homogeneous quasimorphisms of `M`, divided by the homomorphisms, is isomorphic to `H_b^2(G; R)`.

**3.** If the stable commutator length were 0 on the commutator subgroup, every homogeneous quasimorphism would be a homomorphism (C. Bavard, 1991; cited from memory). QED

**The direct reason.** A bounded class `c` of `G` gives a central extension `E` of `G` by the real numbers with a quasimorphism `E -> R` that is the identity on the centre. `F -> G` lifts to `F -> E`, and this kills `R'`. So `M` maps to `E`, and we can restrict the quasimorphism.
