---
rg: 2
id: there-is-an-infinite-torsion-group-of-type-f-infinity
kind: claim
title: There is an infinite group of type F_infinity in which every element has finite order
distinct_from:
  there-is-a-finitely-presented-infinite-torsion-group: that asks only for a finite presentation (type F_2); this asks for a classifying space with finitely many cells in each dimension, the strong form named in parentheses in Zaremsky Problem 1.11.
---

**Note, 2026-12-16.** This stays open, but there is now a candidate: an infinite finitely presented torsion group exists, by OpenAI, [*An infinite finitely presented periodic group*](https://github.com/openai/math/tree/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026), 23 September 2026 (`fp-infinite-torsion-group-via-openai`). Its type beyond `F_2` is not stated in the abstract.

**OPEN.** There is an infinite group `Q` of type F∞ (a `K(Q,1)` with finitely
many cells in each dimension) in which every element has finite order.

This is the form "(or F∞)" of Zaremsky Problem 1.11. It implies
`there-is-a-finitely-presented-infinite-torsion-group` through
`fp-infinite-torsion-group-from-f-infinity-example`.

**Constraint.** A torsion group of type F∞ has infinite cohomological
dimension, since nontrivial finite subgroups force `cd = infinity`. So no
finite-dimensional classifying space can be used, and an example needs an
action on an infinite-dimensional contractible complex with finite stabilizers
(Brown's criterion) or an equivalent algebraic route.

## Attempts

- Before 16 December 2026 we had no finitely presented example, so no candidate for F∞
  was on record.
