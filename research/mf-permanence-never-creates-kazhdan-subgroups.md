---
rg: 2
id: mf-permanence-never-creates-kazhdan-subgroups
kind: claim
title: The groups without infinite Kazhdan subgroups are closed under extensions, graphs of groups, graph products and strongly convergent marked limits
distinct_from:
  reduced-mf-kazhdan-subgroup-gate: that says that reduced MF of a nonsofic group from the known criteria needs an infinite Kazhdan group with MF reduced algebra; this says that the known permanence operations cannot supply such a group from seeds that contain none.
  infinite-kazhdan-group-with-mf-reduced-cstar: that is the open existence question, and its attempts list already says informally that the known permanence results do not reach it; this is the exact statement, with the limit case.
  atiyah-permanence-closure-kazhdan-subgroups-are-rf: nearly the same argument as part 2 here, for the operations and the conclusion of the Strong Atiyah closure; it has no strongly convergent limits.
  kazhdan-groups-in-sofic-permanence-closure-are-lef: that allows marked limits without a norm condition and concludes LEF; here the norm condition forces the Kazhdan subgroups to be finite.
---

A *Kazhdan group* is a countable discrete group with property (T). Let `K` be the class of discrete groups, countable or not, in which every
Kazhdan subgroup is finite.

**Statement.**

1. `K` contains every group with the Haagerup property, in particular every amenable group, and every residually free group.
2. `K` is closed under subgroups, directed unions, extensions (kernel and quotient in `K`), finite-index overgroups, quotients
   by finite normal subgroups, fundamental groups of graphs of groups with vertex groups in `K` and arbitrary edge groups, and graph
   products over arbitrary countable graphs. So it is closed under free products, amalgams, HNN extensions, semidirect products and generalized wreath products.
3. Let `phi_n : F_d -> G_n` and `phi : F_d -> G` be marked groups with `(G_n, phi_n) -> (G, phi)` in the space of marked groups. Suppose that
   `limsup_n ||lambda(phi_n(f))|| <= ||lambda(phi(f))||` for every `f` in `C[F_d]`, with norms in the reduced C-star algebras. If all `G_n`
   lie in `K`, then `G` lies in `K`.

In part 3 the norm condition cannot be dropped: `SL_3(Z)` is a marked limit of the finite groups `SL_3(Z/p)`.

**What it means.** Every group obtained from the groups in part 1 by finitely many of these operations has only finite Kazhdan subgroups.
The permanence theorems for MF reduced group C-star algebras that were found in a search on 2026-12-15 are
instances of these operations: amalgams `G *_H (H x K)`, doubles and graph products (https://arxiv.org/abs/2603.24502), and semidirect products, wreath products
and graph wreath products (https://arxiv.org/abs/2607.29571). The same holds for the marked limits in
`mf-reduced-passes-to-uniformly-exact-limits`; there the strong convergence is Ozawa's theorem (https://arxiv.org/abs/2604.22412), which does not itself mention MF. So none of them, started from the seeds in part 1, gives an infinite Kazhdan group with MF
reduced algebra, or a nonsofic group covered by `reduced-mf-kazhdan-subgroup-gate`. This says nothing about whether such
groups exist.

Parts 1 and 2 are standard. We found no earlier statement of part 3.
