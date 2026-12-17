---
rg: 2
id: non-mf-via-an-equation-for-ranks-without-integers
kind: route
title: "Dead. Let the relations of a group force the ranks of some projections into a homogeneous equation that has real solutions and no solution in integers"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-group-forces-an-irrational-rank-ratio
---

**This road is closed** for projections from finite subgroups and for equations that are derived by arguments valid in every finite factor. The obstacle is a theorem: `finite-subgroup-rank-equations-have-rational-points`.

**The idea.** The square root of 2 is irrational. If the relations of a group force `2r² = n²` for the rank `r` of a projection in `n × n` matrices, there are no matrices. The equation is homogeneous, so repeating a near-representation doesn't remove the contradiction.

**How far it got** (17 December 2026).
1. *Linear conditions.* If finitely many of them have a real solution with the rank of the mark positive, they have a solution in integers of the same kind. So they contradict nothing, as long as they also hold for some tracial state that doesn't kill the mark.
2. *Products of ranks.* In an irreducible representation of a product of commuting subgroups ranks multiply, because it is a tensor product. With one pair, `ρ_1ρ_2 = 1/2` has rational solutions, such as 1 and 1/2. With three commuting copies and `ρ_1ρ_2 = ρ_2ρ_3 = ρ_1ρ_3 = 1/2` the only positive solution is `1/√2` for each. For matrices this is impossible.

**Where it dies.** Ranks multiply in the same way in the finite factor representations of such a product. So an argument of this kind doesn't see the difference between matrices and finite factors. But let `z` be a central element of order `m` in a countable group, and `ζ^m = 1`. Then the group has a factor representation with `z = ζ` in which all projections from finite subgroups have rational rank. If the relations forced an equation without rational solutions in all factor representations with `z = ζ`, the order of `z` would have been smaller than `m` from the start. For `m` prime this means `z = 1`.

**What is not closed.**
- *An equation that matrices satisfy and some finite factor doesn't.*
- *Ranks that are small compared with `n`.* The trace doesn't see them. Example: the exchange of the two halves of `C^a ⊗ C^a` has trace `a`, which is not 0, while its normalized trace `1/a` tends to 0. This alone is not a contradiction: on `C^a ⊗ C^a ⊗ C^2` the exchange times `diag(1,-1)` obeys the same rules on the two halves and has trace 0. A group would have to forbid this second factor.
