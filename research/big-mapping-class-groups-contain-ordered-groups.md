---
rg: 2
id: big-mapping-class-groups-contain-ordered-groups
kind: claim
title: "The mapping class group of every surface of infinite type contains every countable left-orderable group"
distinct_from:
  left-orderable-group-that-is-not-hyperlinear: "That constructs one left-orderable group with a special property; this puts all countable left-orderable groups into mapping class groups."
---

Surfaces are connected and oriented, and their boundary is empty or a finite union of circles. A surface has *infinite type* if its fundamental group is not finitely generated. `Map(S)` is the group of orientation-preserving homeomorphisms of `S` that fix every point of the boundary, up to isotopies that fix every point of the boundary, with the quotient of the compact-open topology. `Aut(Q,<)` is the group of all order-preserving bijections of the rational numbers.

**Theorem.** Let `S` be a surface of infinite type. Then `Map(S)` contains a copy of `Aut(Q,<)`. More exactly:

1. If `S` has infinite genus, the copy can be chosen in the closure of the classes with compact support; it then fixes every end of `S`. If `S` has finite genus, no copy lies in this closure.
2. Every countable left-orderable group is a subgroup of `Map(S)`, and even a discrete one.

**Corollary (surfaces with boundary).** Let `S` be a surface of infinite type with non-empty boundary.

1. The countable subgroups of `Map(S)` are exactly the countable left-orderable groups. So they are the same groups for all such `S`.
2. `Map(S)` is also a subgroup of `Aut(Q,<)`. So if `S'` is a second surface of this kind, each of `Map(S)` and `Map(S')` contains a copy of the other.

**In words.** Take infinitely many handles (or punctures) that run off to infinity, and tie each one by a string to one point of an edge. The strings leave that point in the order of the rational numbers. Every order-preserving shuffle of the strings can be carried out by moving the surface, and in only one way up to isotopy.

**What was known.** For the plane minus a Cantor set the answer is due to Calegari and Chen: the countable subgroups of its mapping class group are exactly the countable *circularly* orderable groups ([arXiv:1907.07903v4](https://arxiv.org/abs/1907.07903v4), Theorem 5.1). That `Map(S)` is left-orderable if `S` has non-empty boundary is known: Feller, Hubbard and Turner, [arXiv:2308.06214v2](https://arxiv.org/abs/2308.06214v2), Proposition 33 (they credit the method to Calegari); a second proof is in Kumar, Sanghi and Singh, [arXiv:2407.14343v2](https://arxiv.org/abs/2407.14343v2), Theorem 3.6. Aougab, Patel and Vlamis ([arXiv:2007.01982v2](https://arxiv.org/abs/2007.01982v2), Theorem 6.2) realize every countable group by isometries if the surface has infinite genus, no planar ends and a self-similar space of ends. New here, as far as we found, is that countable left-orderable groups occur for *every* surface of infinite type. (Searched on 16 December 2026 on arXiv and the web, partly through search excerpts only, and in this repository by page names and in an index of 15 December.)

**Status.** Proved in `big-mapping-class-groups-contain-ordered-groups-proof`. Read twice by one fresh AI agent of the project, who found one false sentence in the first draft (corrected). No human expert has read it.

**Use.** `surface-has-finite-type-iff-its-groups-are-sofic`.
