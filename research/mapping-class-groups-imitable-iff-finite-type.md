---
rg: 2
id: mapping-class-groups-imitable-iff-finite-type
kind: claim
root: true
title: "The symmetries of a surface can be imitated by finite permutations, or by matrices, exactly if the surface has finite type"
distinct_from:
  left-orderable-groups-act-on-all-infinite-surfaces: "That is the embedding theorem that is used here; this page is about approximation by finite permutations and matrices."
  left-orderable-group-that-is-not-hyperlinear: "That page gives one countable group; this one decides the question for the mapping class groups of all surfaces."
---

Conventions as in `left-orderable-groups-act-on-all-infinite-surfaces`: surfaces are connected and orientable, with empty boundary or finitely many boundary circles. Mapping class groups of surfaces of infinite type are uncountable, so we ask about their countable subgroups.

**Theorem.** For a surface `S` the following are equivalent.

1. `S` has finite type.
2. `Map(S)` is residually finite.
3. Every countable subgroup of `Map(S)` is sofic.
4. Every countable subgroup of `Map(S)` is hyperlinear.

For the pure mapping class group `PMap(S)`, which fixes every end, the same holds with "finite genus" in the place of "finite type".

The equivalence of 1 and 2, and its version for `PMap(S)`, is a theorem of Patel and Vlamis ([arXiv:1703.02665](https://arxiv.org/abs/1703.02665), Theorem `thm:rf` of the source; for finite type it is Grossman's). New is that nothing lies between: *as soon as the finite quotients of these groups do not separate their elements, some countable subgroup cannot even be approximated by unitary matrices of finite size.*

**In plain words.** A motion of a surface of finite type can be told apart from standing still by its effect on finitely many things. If the surface has infinitely many holes or handles, this fails, and it fails in the strongest sense: there are countably many motions whose multiplication table cannot be imitated by permutations of finite sets, nor by matrices, even if a small share of errors is allowed. Examples are the plane without a Cantor set, the plane without the integer points, a ladder with infinitely many rungs, and the surface with one end and infinitely many handles.

**Consequence.** There is one countable group, `left-orderable-group-that-is-not-hyperlinear`, that lies in the mapping class group of every surface of infinite type and is not hyperlinear.

**What was known.** For infinite genus without planar ends and with self-similar space of ends, `Map(S)` contains every countable group (Aougab, Patel and Vlamis, [arXiv:2007.01982](https://arxiv.org/abs/2007.01982)), so there the failure of 3 and 4 follows from any group that is not hyperlinear. For the plane minus a Cantor set it follows from the theorem of Calegari and Chen that all countable circularly orderable groups embed ([arXiv:1907.07903](https://arxiv.org/abs/1907.07903), Theorem 5.1), together with the left-orderable group named above. For the other surfaces of infinite type, for instance the plane minus the integer points, the ladder, and all surfaces with boundary, we found nothing on soficity or hyperlinearity (searched on 16 December 2026: this repository, the web, arXiv and Zenodo with the words big mapping class group, infinite-type surface, sofic, hyperlinear).

**What stays open.** Which natural countable subgroups are sofic. For instance the braided Thompson group, or the countable subgroups of `Map(S)` that move all but finitely many pieces of a fixed decomposition of `S` rigidly.

**Status.** Proved in `mapping-class-groups-imitable-iff-finite-type-proof` from the embedding theorem and from `left-orderable-group-that-is-not-hyperlinear`. One fresh AI agent of the project read it and found it correct. No human expert has read it.
