---
rg: 2
id: sofic-full-groups-not-closed-under-products-proof
kind: route
title: The full groups of the two-shift groupoid and of its square are V and 2V
target: sofic-full-groups-are-not-closed-under-products
requires:
  - thompson-v-is-sofic
  - brin-2v-nonsofic-research-proof
---

The topological full group of an ample groupoid of germs on a compact space consists of the homeomorphisms that
agree near every point with an element of the generating pseudogroup.

**`G_2`.** Let `g` be in its full group. Every point has a cylinder neighbourhood on which `g` is `au -> bu`. By
compactness finitely many such cylinders cover, and since two cylinders are nested or disjoint they can be taken
disjoint. So `g` is a table of prefix replacements with input and output cylinders partitioning
`{0,1}^omega`, that is, an element of `V`. The converse is clear.

**`G_2 x G_2`.** Its bisections are locally `(pu,qv) -> (au,bv)`. By compactness every element of the full group is
given by finitely many rectangles. Refining all of them to a common grid makes them disjoint, and a refined
rectangle is again mapped by a prefix replacement on each tape. The image rectangles partition the space because
the element is a bijection. This is the definition of `2V`, and the converse is clear.

`V` is sofic by `thompson-v-is-sofic`, and `2V` is not by `brin-2v-nonsofic-research-proof`.
