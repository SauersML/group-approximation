---
rg: 2
id: rational-bs12-hall-overgroup-in-permutational-bh-class
kind: claim
title: The Hall-type 4-generator solvable overgroup of Q x|_2 Z lies in the permutational Boone--Higman class B_A
distinct_from:
  rational-bs12-hull-in-permutational-bh-class: that is the countable stepping stone D_2; this is one finitely generated group containing it, whose membership would imply that one.
  free-centre-by-metabelian-groups-satisfy-boone-higman: that is the class of free centre-by-metabelian groups F/[F'',F]; this group is (class-2 nilpotent)-by-Z^2 and its Q is not central.
  rational-bs12-hull-embeds-in-a-fg-solvable-group: that constructs the group and proves its basic properties; this asks for its membership in B_A.
---

**ESTABLISHED (2026-12-16)** by `rational-bs12-hall-overgroup-in-permutational-bh-cl-via-bh`, from OpenAI's proof of
the Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

The group `Ĥ = (N x| <T, Σ>)/C` of
`rational-bs12-hull-embeds-in-a-fg-solvable-group` embeds in a finitely presented
group with an action of type (A).

**What is known about `Ĥ`.** It is 4-generated, solvable of derived length at
most 3, and has solvable word problem. It is not residually finite, since it
contains `(Q,+)`. So it is a genuine Boone--Higman input, and the
residual-finiteness routes of the graph do not apply to it.

**Relation to proved classes.**
- Finitely generated metabelian groups lie in `B_A` by the graph's metabelian
  and quasi-linear results. `Ĥ` has derived length 3, and its second derived
  subgroup is the non-residually-finite `Q`.
- Among the permanence results, `free-solvable-groups-satisfy-permutational-boone-higman`
  and `product-variety-free-groups-satisfy-permutational-boone-higman` treat
  quotients of free groups by characteristic verbal subgroups. `Ĥ` is a
  quotient of such a group by a non-verbal central subgroup, `C`, and `B_A` is
  not known to pass to such quotients.

## Attempts

None recorded before 2026-09-17.
