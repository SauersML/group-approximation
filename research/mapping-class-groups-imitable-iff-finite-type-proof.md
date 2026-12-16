---
rg: 2
id: mapping-class-groups-imitable-iff-finite-type-proof
kind: route
title: "A left-orderable group that is not hyperlinear lies in every big mapping class group, and all other mapping class groups are residually finite"
target: mapping-class-groups-imitable-iff-finite-type
requires:
  - left-orderable-groups-act-on-all-infinite-surfaces
  - left-orderable-group-that-is-not-hyperlinear
---

*1 implies 2.* Grossman; see Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), Theorem `thm:rf` of the source, part 2. For `PMap(S)` and finite genus it is part 1 of the same theorem. (Boundary circles do no harm: glue a one-holed torus to each of them. This keeps finite type and finite genus, and the mapping class group of the smaller surface embeds in that of the larger one.)

*2 implies 3.* Subgroups of residually finite groups are residually finite, and countable residually finite groups are sofic.

*3 implies 4.* Sofic groups are hyperlinear, since permutation matrices are unitary.

*4 implies 1.* Let `G` be the countable left-orderable group of `left-orderable-group-that-is-not-hyperlinear`. If `S` has infinite type, then `G` embeds in `Map(S)` by `left-orderable-groups-act-on-all-infinite-surfaces`, part 1, and so 4 fails. If `S` has infinite genus, then `G` embeds in `PMap(S)` by part 2 of the same theorem. []
