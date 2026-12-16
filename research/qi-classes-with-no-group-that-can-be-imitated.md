---
rg: 2
id: qi-classes-with-no-group-that-can-be-imitated
kind: claim
title: "There is a torsion-free hyperbolic group such that no group quasi-isometric to it is sofic"
distinct_from:
  soficity-not-visible-in-unlabelled-cayley-graphs: "There a nonsofic group looks exactly like a residually finite one. Here everybody who looks like the group is nonsofic."
  torsion-free-nonsofic-hyperbolic-group: "That is one nonsofic hyperbolic group, by Sandhu and Thom; here a whole quasi-isometry class contains no sofic group."
---

**In plain words.** Is "can be imitated by finite things" visible from far away? In general it is not: two groups can have the same network of steps, and only one of them is sofic. But sometimes it is. There is a group such that everybody who looks like it from far away is a group that finite permutations cannot imitate.

**Theorem.**

1. There is a torsion-free hyperbolic group `G` with a finite classifying space such that no finitely generated group quasi-isometric to `G` is sofic. In particular none is residually finite.
2. There is a finitely generated group `G'` such that no finitely generated group quasi-isometric to `G'` is sofic, or hyperlinear, or MF.

**So there are three kinds of landscapes.**

| Groups that look like it from far away | Example |
|---|---|
| all are sofic | the groups `Z^d`, free groups, every amenable group |
| some are sofic and some are not | `Sp(10,Z) x Z/3`, given a preprint of Thom (`soficity-not-visible-in-unlabelled-cayley-graphs`) |
| none is sofic | the group `G` above, given the preprint of Sandhu and Thom |

(First line: a group quasi-isometric to an amenable one is amenable; a group quasi-isometric to a free group has a free subgroup of finite index.)

**A rule behind it.** Let `Prop` be a property of countable groups that passes to subgroups, to groups in which a group with the property has finite index, and to quotients by finite normal subgroups. If a finitely generated group `K` of finite asymptotic dimension does not have `Prop`, then `K` is contained in a finitely generated group `G` such that no group quasi-isometric to `G` has `Prop`. Residual finiteness, soficity and hyperlinearity are such properties.

**Stronger.** Every finitely generated group `K` can be forced into all groups that look like some `G`, and `G` can be chosen finitely presented if `K` is: `every-fg-group-can-be-forced-into-a-qi-class`. This gives part 2 with a finitely presented group, and the rule for every property that passes to subgroups.

**What we do not know.** Are there two quasi-isometric groups of which only one is hyperlinear? (For MF there are: `mf-not-visible-in-unlabelled-cayley-graphs`.) Thom's preprint https://arxiv.org/abs/2612.24298 announces work of A. Dogon on `Sp(16,Z)` that would give such a pair; one web search on 16 December 2026 did not find that paper. Are there two quasi-isometric *hyperbolic* groups of which only one is sofic?

**Status.** Written proof by an AI agent, checked by one AI reader; a few missing words named in the review were added afterwards. No human expert and no proof assistant has checked it. Part 1 uses the preprint of Sandhu and Thom, https://arxiv.org/abs/2610.24836; part 2 uses results of this repository. No priority is claimed; what we searched is written in `finite-asdim-groups-embed-in-qi-rigid-groups`.
