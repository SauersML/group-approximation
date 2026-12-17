---
rg: 2
id: gem-fg-group-with-two-classes-is-imitable
kind: claim
title: Some infinite finitely generated group in which all nontrivial elements are conjugate is weakly sofic
distinct_from:
  gem-rigid-norms-do-not-stop-imitation: "That has a countable sofic group with this property, which is not finitely generated. This asks for a finitely generated one."
  osin-torsion-free-two-conjugacy-class-groups-exist: "That says that finitely generated groups with two conjugacy classes exist. This asks whether one of them can be imitated by finite groups."
---
**OPEN.**

## Why both answers are useful

- *If the answer is no*, then the finitely generated groups with two conjugacy classes of Osin (`osin-torsion-free-two-conjugacy-class-groups-exist`) are not weakly sofic, and
  `non-weakly-sofic-group-exists` holds.
- *If the answer is yes*, then even the greatest possible symmetry, together with finite generation, is no obstacle to imitation.

## What is known

- Without "finitely generated" the answer is yes, even for sofic groups: `gem-rigid-norms-do-not-stop-imitation`, part 3.
- Such a group is simple. So it is weakly sofic exactly if it has rank models over finite fields (`fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`).
- In every imitation of such a group the elements `g != 1` all have the same distance to 1 in the limit. But at no finite stage is there one error for all pairs that is
  small compared with this distance: `gem-one-error-for-all-pairs-is-impossible` with `N = 1`.

## Attempts

- **Embed the countable example in a finitely generated sofic group and keep the property.** The usual embeddings use wreath products with `Z`. They create normal subgroups and lengths that
  measure the size of the support, so the property is lost. Adding letters again makes all elements conjugate, but the number of letters is infinite.
- **Follow the construction of the finitely generated groups.** It adds relations that make the infinitely many letters words in the first few of them. Each step is a quotient of a
  relatively hyperbolic group, and no permanence result for soficity or weak soficity is known to us for these quotients.
- **What would settle it with no.** An argument that uses that finitely many elements generate the group, that all nontrivial elements have one common distance to 1, and that the
  target is finite. The countable example shows that finite generation has to be used.
