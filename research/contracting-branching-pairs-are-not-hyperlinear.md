---
rg: 2
id: contracting-branching-pairs-are-not-hyperlinear
kind: claim
title: "A branching pair with arbitrarily strong contractions becomes abelian in every tracial matrix model"
distinct_from:
  branching-kazhdan-pairs-are-not-hyperlinear: "That assumes property (T) of the two subgroups; this assumes only a contraction condition, and depends on the group-free statement about rooms instead of internal commutants."
  brin-2v-tracial-collapse: "That is the single group 2V; this lists the properties of 2V that the direct argument uses."
---

**What it rests on.** This depends on `no-rooms-in-matrix-algebras`, which is proved in Lean (`no_rooms`; route `no-rooms-in-matrix-algebras-lean`). The step from groups to rooms is written out and is not in Lean.

`B^g = g B g^(-1)`. Let `(A,D)` be a branching pair in a group `G`, as defined in `branching-kazhdan-pairs-are-not-hyperlinear`, with finite generating sets `S_A`, `S_D`. For a vector `v` in a
unitary representation of `G` put `E_A(v)^2 = Σ_(s in S_A) ‖sv − v‖^2`, and `E_D` in the same way. Suppose

> **(K)** For every `ρ > 0` there are `u in G` and probability measures `ν` on `A` and `ν'` on `D` with finite supports, such that `D^u ≤ D`, `A^(u^(-1)) ≤ A`, and in every unitary representation of `G`, for every vector `v`,
> `E_A(u ν v) ≤ ρ E_A(v)` and `E_D(u^(-1) ν' v) ≤ ρ E_D(v)`.

Then for every homomorphism `π` from `G` to the unitary group of a tracial ultraproduct of matrix algebras, `π(A)` and `π(D)` are abelian.

**What the argument for 2V uses.** With this theorem the direct argument for 2V splits into three parts:

- the incidences: 2V has a branching pair, the groups acting on the two halves of the square;
- the condition (K), which is the smoothing lemma of that argument, with `u` a power of a map that stretches one half and squeezes the other;
- the statement about rooms, which contains no group.

It uses nothing else about 2V: not simplicity (only to pass from `[A,A]` to the whole group), not finite presentation, not property (T).

**(K) and property (T).** If `A` and `D` are Kazhdan, (K) holds with `u = 1`. Thompson's group `V` has a branching pair of finitely generated groups that are not abelian. If `V` is sofic, then no such pair in `V` satisfies (K).
