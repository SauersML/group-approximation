---
rg: 2
id: central-quotients-of-sofic-groups-carry-no-balanced-system
kind: claim
title: The finite subgroups of a central quotient of a sofic group lift compatibly to a sofic group, so such a quotient contains no realization of a balanced system of local groups
distinct_from:
  local-group-systems-obstruct-rank-models: that excludes realizations in groups that are linear sofic in the characteristic of the system, in particular in sofic groups; this excludes them in central quotients of sofic groups, which need not be sofic.
  central-cyclic-quotient-can-destroy-soficity: that shows that a central quotient of a sofic group can be nonsofic; this shows that such a quotient still lacks one particular source of nonsoficity.
---

Balanced systems and their realizations are defined in `local-group-systems-obstruct-rank-models`. Let `p` be the characteristic of the system and `(Z/l)^2` its local group.

1. Let `Lambda` be a countable sofic group, `C` a central subgroup and `Y = Lambda/C`. There are a sofic group `E` and a surjective homomorphism `E -> Y` whose kernel is central and a vector space over the rational numbers. For every finite
   subgroup `B` of `Y` there is exactly one homomorphism `s_B : B -> E` whose composition with `E -> Y` is the inclusion, and `s_B` restricts to `s_(B')` on every subgroup `B'` of `B`.
2. If `Lambda` is a sofic group and `C` a central subgroup, then `Lambda/C` contains no realization of a balanced system.
3. If `Lambda` is linear sofic over a field of characteristic `p`, and `C` is a central subgroup without elements of order `l`, then `Lambda/C` contains no realization of the system.

**Consequence for `hyperlinear-group-realizes-a-balanced-system`.** The hyperlinear nonsofic groups of Burton and Juschenko, arXiv:2612.02968 (preprint), Theorem A, Remark 2.3 and Theorem C (rank `n >= 5`), are central quotients of groups whose finitely
generated subgroups are residually finite. So they contain no realization. This uses only the description of the groups, not the proof that they are nonsofic. A hyperlinear group with a realization is not a subgroup of a central quotient of a sofic group.

**What this does not say.** It does not say that these groups are surjunctive. A realization in a group `Gamma` makes a larger group, built from `Gamma`, nonsurjunctive; this construction cannot start from these groups.

**Credit.** A short consequence of standard facts: cohomology of finite groups with uniquely divisible coefficients vanishes in positive degrees, soficity has the permanence properties of Elek and Szabo, and it passes to quotients by finite normal subgroups. That the argument gives part 1, and the direct argument in the proof of part 3, were pointed out by the first referee.
