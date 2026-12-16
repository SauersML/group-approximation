---
rg: 2
id: countable-decidable-groups-lie-in-b-a
kind: claim
title: Every countable group with solvable word problem lies in the permutational Boone-Higman class B_A, so it embeds in a finitely presented simple group
distinct_from:
  permutational-boone-higman-conjecture: that is the statement for finitely generated groups; this adds the groups that are countable but not finitely generated, such as GL_n(Q).
  countable-decidable-groups-embed-in-fp-simple-groups: that gives a finitely presented simple host; this gives in addition a host with an action of type (A).
  permutational-host-forms-agree-for-countable-inputs: that shows that several forms of the permutational property agree for every group; this says that the property holds for all countable groups with solvable word problem.
---

Let `B_A` be the class of groups that embed in a group with an action of type (A). Such an action is faithful, the
group is finitely presented, point stabilizers are finitely generated, and there are finitely many orbits of
two-element subsets (`type-a-action-gives-boone-higman-for-subgroups`).

**ESTABLISHED (2026-12-16)** by `countable-decidable-groups-lie-in-b-a-proof`, from OpenAI's proof of the
Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`).

**Statement.** Let `G` be a countable group with solvable word problem: it has a finite or infinite enumerated
generating set and an algorithm that decides which words in it are trivial. Then `G ∈ B_A`. In particular `G` embeds
in a finitely presented simple group.

**Use.** Many pages of this graph ask for such an embedding for one class of groups. For each of them it is enough to
check that the word problem is solvable.
