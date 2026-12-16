---
rg: 2
id: commuting-infinite-subgroup-families-proof
kind: route
title: Start the commensurated chain with two commuting infinite subgroups, using the product theorem, and add the rest one at a time
target: commuting-infinite-subgroup-families-fixed-price-one
requires:
  - fpbs-infinite-centralizer-forces-price-one
  - gaboriau-commensurated-chain-fixed-price-criterion
---

**Countable subfamily.** `N` is countable. For each element of `N` choose finitely many indices whose subgroups generate
a group containing it, and join all chosen indices to one another by finite paths in the graph. This gives a countable
`J ⊆ I`, which may be taken with at least two elements, such that the induced graph on `J` is connected and
`(H_j)_(j ∈ J)` generates `N`.

**Enumeration.** List `J` as `j_1, j_2, ...` (finite or infinite, without repetition) so that every `j_n` with `n ≥ 2`
is adjacent to some earlier `j_m`. To do this, fix any list of `J`, start with its first element, and at each step
append the new vertices of a finite path from the current finite set to the first element not yet listed, in the order
in which the path leaves the set.

**First stage.** Let `Λ_2 = <H_(j_1), H_(j_2)>`. The two subgroups commute, so each is normal in `Λ_2`, and both are
infinite. By `fpbs-infinite-centralizer-forces-price-one`, `Λ_2` has fixed price one.

**Next stages.** Let `Λ_n = <H_(j_1), ..., H_(j_n)>`. For `γ ∈ H_(j_(n+1))` there is `m ≤ n` such that `γ` centralizes
`H_(j_m) ≤ Λ_n`. So `γ^(-1) Λ_n γ ∩ Λ_n ⊇ H_(j_m)` is infinite. The union of the `Λ_n` is `N`. By
`gaboriau-commensurated-chain-fixed-price-criterion`, started at `Λ_2`, `N` has fixed price one.

**From `N` to `G`.** Apply the same criterion to the chain `N ≤ G ≤ G ≤ ...`. If the family is invariant under
conjugation, `N` is normal and `g^(-1) N g ∩ N = N` is infinite for every `g`.

**Example.** In a graph product the vertex groups generate, embed, and commute along edges, so the commutation graph
contains the given connected graph. ∎
