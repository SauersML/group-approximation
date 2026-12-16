---
rg: 2
id: virtually-polycyclic-is-a-qi-invariant
kind: claim
title: "Every finitely generated group quasi-isometric to a virtually polycyclic group is virtually polycyclic (OpenAI)"
---
**ESTABLISHED (literature import)** by `virtually-polycyclic-is-a-qi-invariant-via-openai`. The theorem is due to
OpenAI, [*Quasi-isometric recognition of virtually polycyclic groups*](https://github.com/openai/math/tree/main/preprints/quasi-isometric-recognition-of-virtually-polycyclic-groups-September-24-2026), 24 September 2026.

**In plain words.** A group is polycyclic if it is built from finitely many cyclic groups, one on top of the other. Whoever
sees only the rough large-scale shape of the group can still tell that it is of this kind, up to finite index.

**Statement.** Let `P` be a finitely generated virtually polycyclic group and `H` any finitely generated group. If `H` and `P`
are quasi-isometric, then `H` is virtually polycyclic. Equivalently (their Corollary 1.2): a finitely generated group
quasi-isometric to a lattice in a connected, simply connected, solvable Lie group has a finite-index subgroup that is a uniform
lattice in some such Lie group.

**History, as told in the paper.** This is the recognition conjecture of Eskin, Fisher and Whyte. Known before: the virtually
nilpotent case (Gromov), the group Sol (Eskin, Fisher, Whyte), nondegenerate split abelian-by-abelian unimodular groups (Peng).

**What it gives us.** Everything that virtually polycyclic groups have is now visible from far away: a finitely generated group
that is quasi-isometric to one of them is residually finite, amenable, finitely presented, and all its subgroups are finitely
generated. Compare `amenability-is-a-quasi-isometry-invariant`, which gives only amenability, and
`every-fg-group-can-be-forced-into-a-qi-class`, where the shape forces a prescribed subgroup instead.

**Not said.** The Lie group in the conclusion may differ from the one in the hypothesis. The theorem does not say which
virtually polycyclic groups are quasi-isometric to each other.
