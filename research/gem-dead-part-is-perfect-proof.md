---
rg: 2
id: gem-dead-part-is-perfect-proof
kind: route
title: Divide by the commutator subgroup of the dead part and use that abelian kernels do no harm
target: gem-dead-part-is-perfect
requires: [residually-solvable-by-weakly-sofic-is-weakly-sofic]
---

Write `D = D(E)`. A group that is residually weakly sofic is weakly sofic, because weak soficity passes to direct products and subgroups. So `E/D` is weakly sofic.

**1.** `[D, D]` is normal in `E`. The group `E/[D, D]` has the abelian normal subgroup `D/[D, D]` with weakly sofic quotient `E/D`. By
`residually-solvable-by-weakly-sofic-is-weakly-sofic` the group `E/[D, D]` is weakly sofic. By the definition of `D`, `D` is contained in `[D, D]`.

**2.** Let `A` be a solvable normal subgroup and `1 != a in A n D`. If `E/A` were weakly sofic, then `E` would be weakly sofic by the same theorem, and `D = 1`, a contradiction. If `D` were contained in `A`, then `D` would be
solvable and perfect, so trivial, again a contradiction.

**3.** Use 2 with `A = <c>`: if `E/<c>` is weakly sofic, then `E` is weakly sofic, so `c` is not in `D(E) = 1` unless `c = 1`. []
