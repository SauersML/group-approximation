---
rg: 2
id: three-rooms-contain-a-free-group
kind: claim
title: "A nonabelian group with a commuting mirror image and three rooms forces a free subgroup and any number of commuting copies, and excludes hyperbolic groups; so the copying criteria never give a torsion group, a group with a law or a hyperbolic group"
distinct_from:
  one-mirrored-cheap-copy-excludes-matrix-models: "That adds a cheap copying map to a mirror and rooms and excludes matrix models. This uses only the mirror and three rooms and says which groups can never have them."
  piecewise-projective-groups-have-no-infinite-hotel: "That shows that groups with finitely many pieces on the line or circle contain no infinite hotel with moves that act in all rooms. This is about all groups, and needs neither infinitely many rooms nor such moves."
  haagerup-groups-pay-sqrt-n-for-copies: "That is a lower bound for the price of copies in groups with the Haagerup property. No price occurs here."
---

**The question.** Three criteria of this repository show that a group is not hyperlinear because it contains copies of one of its subgroups, a mirror and rooms. Can they give an example that is a torsion group, or that has no free subgroups, or that is hyperbolic? For "not sofic" such examples exist (`ersoy-nonsofic-tarski-monsters`, `torsion-free-nonsofic-hyperbolic-group`). The answer is no, and the reason is short.

**In words.** Let a nonabelian group `A` commute with its mirror image `A'`. A room is a place to which `A` can be carried; seen from one room, all other rooms lie on the side of the mirror. Three rooms are enough for ping-pong: a product of mirrors, each in another room than the one before, throws `A` to the other side, so it is not 1.

## The theorem

Let `G` be a group, `A` a subgroup of `G` that is not abelian, and `m` an element of `G` such that `m^2` normalizes `A` (for example `m^2 = 1`). Put `A' = m A m^-1`, and suppose that every element of `A` commutes with every element of `A'`. Let `q_1, q_2, q_3` be elements of `G` ("three rooms") with

    (R)    g A g^-1  is contained in  A'      for all g = q_i^-1 q_j,  i != j.

Then:

1. `G` contains a free group of rank 2. More precisely, with `t_i = q_i m q_i^-1`, the elements `t_1 t_2` and `t_1 t_3` generate one. If `m^2 = 1`, then `t_1, t_2, t_3` generate the free product of three groups of order 2.
2. For every `n` there are `n` subgroups of `G` that are conjugate to `A` and commute with each other; one of them is `A` itself. For the group `P` that they generate, `P/Z(P)` is isomorphic to the direct product of `n` copies of `A/Z(A)`, where `Z` denotes the center. If some `a` in `A` has no power `a^k`, `k != 0`, in `Z(A)`, then `G` contains the free abelian group `Z^n` for every `n`.
3. `G` is not hyperbolic.

If there are more than three rooms, item 1 holds for all of them, with the same proof: if `m^2 = 1`, then `t_1, ..., t_r` generate the free product of `r` groups of order 2. Two rooms are not enough: take a finite nonabelian group `A`, let `G` be the semidirect product of `A x A` and the exchange `m` of the two factors, take `A x 1` in the place of `A`, and `q_1 = 1`, `q_2 = m`. This `G` is finite, so all three items fail.

## Consequences

- *For the three criteria.* `one-mirrored-cheap-copy-excludes-matrix-models`, `calming-average-excludes-matrix-models` and `nonhyperlinear-by-copies-of-a-perfect-group` (with `c != 1`) all contain the hypotheses of the theorem; the check is at the end of the proof. So a group to which one of them applies contains a free group of rank 2. It is not a torsion group, satisfies no law and is not hyperbolic. If `A` has an element no power of which is central in `A`, it contains `Z^n` for every `n`, so its cohomological dimension is infinite.
- *For the open cells.* Whether a hyperbolic group, a group of cohomological dimension 2, a torsion group or a group without free subgroups can fail to be hyperlinear is open as far as we found; these criteria cannot decide it. `notes/which-properties-can-a-bad-group-have.md` has the table.

**What this does not say.** It is a statement about a method. It does not say that the groups in these classes are hyperlinear. It also says nothing about the examples by rigidity, which use no rooms.

**Novelty.** The argument is a form of ping-pong. We know no source for the statement; one web search on 2026-12-16 (topic words: commuting conjugates, free subgroup, mitotic and binate groups, hyperbolic) found none. Commuting conjugates alone do not give a free subgroup: finite groups can contain them.

**Status.** Proved by hand in `three-rooms-contain-a-free-group-proof`. One AI agent of the project who had not seen it before checked every line of a first version, which assumed more rooms, and found it correct. The step from three rooms to any number of copies was proposed by this reader and checked by the author; the reader then read the whole text again. Another agent, who had no part in the argument, then checked this step (item 2) line by line and found it correct. No human expert has read it, and it is not formalized.
