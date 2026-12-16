---
rg: 2
id: one-way-streets-fail-on-congruence-quotients
kind: claim
title: "On all congruence quotients of the Janzen-Wise lattice of level prime to 6 a fixed share of the points breaks the rules for one-way streets"
distinct_from:
  one-way-streets-make-the-janzen-wise-group-sofic: that shows that signs with few broken rules would make the group sofic; this shows that the most natural finite sets do not have such signs.
---

**Setting.** `Gamma` is the lattice of Janzen and Wise, and the *sign rules* for a function `s : V -> {+1,-1}` on a finite `Gamma`-set `V` are those of `one-way-streets-make-the-janzen-wise-group-sofic`:

```text
s(vx) = s(v),     s(vya) = s(va),     s(vb) = -s(va).
```

Let `rho : Gamma -> D^*/Q^*` and `R = Z[1/2] < x_0, y_0 >` be as in `janzen-wise-lattice-maps-onto-a-quaternion-lattice` and its proof. The image of `Gamma` lies in the units of `R[1/3]` modulo scalars. For `N` prime to 6 let `Lambda(N)` be the group of all classes `+-z`, where `z` in `R[1/3]` has norm 1 and `z - 1` is divisible by `N`. It is a normal subgroup of finite index in `rho(Gamma)`. As 2 and 3 are invertible in `R[1/3]`, these are all principal congruence subgroups.

**Statement.** There is a constant `c > 0` such that for every `N` prime to 6, for every finite nonempty `Gamma`-set `V` on which `Gamma` acts through `rho(Gamma)/Lambda(N)`, and for every `s : V -> {+1,-1}`, at least `c |V|` points of `V` break one of the sign rules.

**Why.** The directions of the street through a point are the two cyclic orders of the three edges at a vertex `w` of the tree at the prime 2. The stabilizer of `w` permutes these edges, and a rule-abiding sign has to change with the sign of the permutation. This is a condition modulo 2. The finite set sees only `N`, which is prime to 2, and the congruence quotients are expanders. So the sign has
nothing to hold on to.

**For a search.** Permutations that satisfy the four relators everywhere and come from congruence quotients are useless. One needs mistakes in the relators, or a finite quotient of `Gamma` of another kind. Whether `rho(Gamma)` has finite quotients that are not congruence quotients is a case of Serre's congruence subgroup problem that we have not seen settled.

**What it does not say.** It is not an obstruction to soficity, and it says nothing about permutations that satisfy the relators only almost everywhere. The constant is not calculated.

**Origin.** The expectation, with the main reason, is due to the referee `ga-ubh-referee-4` of the page on one-way streets.
