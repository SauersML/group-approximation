---
rg: 2
id: fp-finitary-overgroups-via-two-transitive-hosts
kind: route
title: Two-transitive hosts give type (A) actors, and these give finitary overgroups
target: decidable-groups-embed-in-fp-finitary-overgroups
requires:
  - decidable-groups-lie-in-fp-two-transitive-groups
  - permutational-boone-higman-iff-finitary-alternating-hosts
---

Let `G` be finitely generated with solvable word problem. By OpenAI's theorem, `decidable-groups-lie-in-fp-two-transitive-groups`,
`G` lies in a finitely presented group `Γ_0` with a faithful two-transitive action on a countably infinite set and finitely
generated point stabilizers. A two-transitive action has one orbit of two-element subsets, so this action is of type (A). By (1 ⇒ 2)
of `permutational-boone-higman-iff-finitary-alternating-hosts`, `G` embeds in a finitely presented group `Γ` that
acts faithfully on an infinite set `X` with `Alt_fin(X) <= Γ`. `X` is countable, since the countable group `Γ` is transitive on
it. ∎

There one can take `X = Ω`, the proper nonempty clopen subsets of the Cantor set, and `Γ = FSym(Ω) ⋊ SV_(Γ_0)`.
