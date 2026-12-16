---
rg: 2
id: micro-supported-determinant-bound-forces-finiteness
kind: claim
title: For groups of homeomorphisms with torsion prime to p in every rigid stabilizer, the determinant conjecture for the group itself forces stable finiteness mod p
distinct_from:
  wreath-determinant-bound-forces-stable-finiteness: that needs the determinant conjecture for the larger group C_l wr G; this needs it only for G, for groups that contain enough torsion with small support.
  micro-supported-groups-have-fixed-price-one: that is a theorem on cost for the same kind of action; this is about determinants and group algebras.
---
Let `p` be a prime and `G` a group.

1. **Criterion.** Suppose that for every finite `S ⊆ G \ {1}` there is a projection `e = e* = e^2 ≠ 0` in `Z_(p)[G]` with
   `e t e = 0` for all `t ∈ S`. If every square matrix over `Z[G]` that is invertible over `Q[G]` has determinant at least `1`,
   then `K[G]` is stably finite for every field `K` of characteristic `p`.
2. **Homeomorphism groups.** The hypothesis on projections holds when `G` acts faithfully by homeomorphisms on a Hausdorff
   space `X` such that for every nonempty open `U ⊆ X` some nontrivial element of finite order prime to `p` is the identity
   outside `U`.

**Quantitative form.** Let `X, Y ∈ M_d(F_p[G])` with `XY = I ≠ YX`, and let `s + 1` be the number of group elements in one
nonzero entry of `I - YX`. In case 2, let `n >= 2` be prime to `p`, and suppose that for every nonempty open
`U` some element of order exactly `n` is the identity outside `U`. Then there is a matrix in
`M_(2d+1)(Z[G])`, invertible over `Q[G]`, with determinant `q^(-θ)`, where `θ = ((n - 1)/n^2)^s` and `q > 1` is any power of
`p` with `q = 1 mod n^(2s)`.

**Relation to OpenAI's construction** (*A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026,
<https://github.com/openai/math>). The passage from `e` to the factorization in item 1 is their Proposition 2.2. Their projection lives in a wreath product, where a free supply of commuting cyclic
groups separates `1` from `S`. Here disjoint supports do the same inside `G`, so no larger group is needed.

**Limit.** Nothing is said about torsion-free groups.

Route: `micro-supported-determinant-bound-forces-finiteness-proof`.
