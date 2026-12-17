---
rg: 2
id: some-group-has-a-vector-rule-without-rest-states
kind: claim
title: "Some group with a central element z of order 2 has a continuous rule, made from the group with z = -1, that moves every line in every representation"
refuted_by:
  - vector-rules-in-tracial-algebras-have-rest-states
---

**REFUTED** by `vector-rules-in-tracial-algebras-have-rest-states`.

**Statement.** There are a group `G`, a central element `z` of order 2 in `G` and a rule `c` on `A = C*(G)/(z + 1)` without a rest state. Here a rule is a continuous map `c : S(A) → A`; it sends a unit vector `v` with state `phi` to `c(phi)v`. A rest state is one with `c(phi)v = lambda v` for some number `lambda`.

**Why it was wanted.** On `C^n` every such rule leaves some vector on its line, for every `n`, because the Euler number of complex projective space isn't 0. So such a group would not be MF: see `non-mf-via-a-rule-that-moves-every-line`.

**Why it is false.** `A` has a tracial state, with `1 → 1`, `z → -1` and `g → 0` for all other `g`. In an algebra with a tracial state every rule has a rest state.
