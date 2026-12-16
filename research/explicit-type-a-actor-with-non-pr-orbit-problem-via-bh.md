---
rg: 2
id: explicit-type-a-actor-with-non-pr-orbit-problem-via-bh
kind: route
title: The two-transitive group behind the explicit simple group is such an actor
target: explicit-type-a-actor-with-non-pr-orbit-problem
requires:
  - boone-higman-compiler-never-runs-the-decider
---

Take the group `G_U` and the program `e` of `kourovka-7-19-via-total-compiler`: the word problem of `G_U` is solved by
`e`, and it is not primitive recursive, because `[a, t^x a t^(-x)] = 1` in `G_U` iff `x ∈ U`, and `χ_U` is not
primitive recursive. By the addendum in `boone-higman-compiler-never-runs-the-decider`, the program writes down for
`(2,e)` a finite presentation of a group `Γ` that contains `G_U` and acts faithfully and two-transitively on a set,
with finitely generated point stabilizers. This action is of type (A). The orbit problem contains the word problem of
`Γ`. If that were primitive recursive, the word problem of the subgroup `G_U` would be too. ∎
