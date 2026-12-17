---
rg: 2
id: bernoulli-shift-disjoint-from-all-cpe-actions-proof
kind: route
title: An action with completely positive Rokhlin entropy cannot be free here, so its stabilizers are infinite and its naive entropy is zero
target: bernoulli-shift-disjoint-from-all-cpe-actions
requires:
  - tester-host-has-zero-rokhlin-entropy
  - positive-rokhlin-entropy-action-gives-positive-supremum
  - positive-naive-entropy-forces-finite-stabilizers
  - zero-naive-entropy-is-disjoint-from-bernoulli-shifts
---
`H` and `B` are as in the theorem.

**Part 1.** `B` is ergodic, so its factors are ergodic. An essentially free one has Rokhlin entropy 0 by the first condition on `H`.

**Part 2.** Let `Y` be an action of `H` with completely positive Rokhlin entropy. If `Y` is a single point, there is nothing to show. Let `Y` be nontrivial.

*`Y` is ergodic.* Otherwise there is an invariant set with measure strictly between 0 and 1. It gives a factor with two points on which `H` acts trivially. The partition into these two points generates, and its entropy given the invariant sets is 0. So this nontrivial factor has Rokhlin entropy 0, a contradiction.

*`Y` is not essentially free.* Otherwise its Rokhlin entropy is 0 by the first condition on `H`. But `Y` is a nontrivial factor of itself.

*The stabilizers are infinite at almost every point.* The set of points with finite stabilizer is invariant. Suppose that it has full measure. There are only countably many finite subgroups of `H`. The map from a point to its stabilizer carries the measure of `Y` to an ergodic measure on this countable set that is invariant under conjugation. So this measure is the uniform measure on one finite conjugacy class of finite subgroups. Let `E` be the union of these subgroups. It is a finite set, invariant under conjugation, and its elements have finite order. By Dicman's lemma `E` generates a finite normal subgroup. By the second condition on `H` it is 1. So almost all stabilizers are trivial and `Y` is essentially free, which was excluded.

*End.* By `positive-naive-entropy-forces-finite-stabilizers` the action on `Y` has naive entropy 0. By `zero-naive-entropy-is-disjoint-from-bernoulli-shifts`, part 2, it is disjoint from every Bernoulli shift, so from `B`.

**Part 3.** The diagonal joining of `B` with itself is not the product, because `B` is not a single point.

**Part 4.** Let `P` be the partition of `B` by a set in the base with measure strictly between 0 and 1, read at the coordinate 1. If the base has no such set, it is a single point up to measure zero. The translates of `P` are independent, so `H(P^F) = |F| H(P)` for every finite `F`, and `h(P) = H(P) > 0`.

**The example.** Let `H = G_p × (C_2 wr Z)`, with `G_p` infinite and torsion-free.
- *Rokhlin entropy.* By item 2 of `tester-host-has-zero-rokhlin-entropy` the supremum of the finite Rokhlin entropies of the essentially free ergodic actions of `H` is 0. By `positive-rokhlin-entropy-action-gives-positive-supremum` an action with infinite Rokhlin entropy would make this supremum positive. So all these entropies are 0.
- *Finite normal subgroups.* Let `N` be one. Its image in `G_p` is finite, so it is 1. So `N` lies in `C_2 wr Z`. Its image in `Z` is finite, so it is 0. So `N` is a finite subgroup of the direct sum of copies of `C_2` over `Z`, and it is invariant under the shift. An element that is not 1 has infinitely many different shifts. So `N = 1`.

The group `H` is not sofic. For sofic groups every nontrivial Bernoulli shift has positive Rokhlin entropy, because sofic entropy is a lower bound for it and equals the entropy of the base (Bowen).
