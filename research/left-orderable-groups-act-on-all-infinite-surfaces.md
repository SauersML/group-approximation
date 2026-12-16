---
rg: 2
id: left-orderable-groups-act-on-all-infinite-surfaces
kind: claim
root: true
title: "Every countable left-orderable group embeds in the mapping class group of every surface of infinite type"
distinct_from:
  mapping-class-groups-imitable-iff-finite-type: "That page draws the consequence for approximation by finite permutations and matrices; this one is the embedding theorem and does not mention approximation."
---

**Conventions.** A surface is connected, orientable and second countable; its boundary is empty or consists of finitely many circles. It has *finite type* if its fundamental group is finitely generated, and *infinite type* otherwise. `Map(S)` is the group of orientation-preserving homeomorphisms of `S` that fix the boundary pointwise, up to isotopies that fix the boundary pointwise. `PMap(S)` is the subgroup that fixes every end.

**Theorem.** Let `G` be a countable left-orderable group and `S` a surface of infinite type.

1. `G` embeds in `Map(S)`.
2. If `S` has infinite genus, then `G` embeds even in `PMap(S)`.

**Corollary.**

- If `S` has infinite type and nonempty boundary, then the countable subgroups of `Map(S)` are exactly the countable left-orderable groups.
- A countable group embeds in `Map(S)` for *every* surface `S` of infinite type if and only if it is left-orderable. (Surfaces with boundary are included here. If only surfaces without boundary are considered, we prove only "if".)

The new half of the corollary is the theorem. The other half is known: if the boundary is not empty, `Map(S)` is left-orderable (Feller, Hubbard and Turner, [arXiv:2308.06214](https://arxiv.org/abs/2308.06214), Proposition `prop_mcgleftorder` of the source; Kumar, Sanghi and Singh, [arXiv:2407.14343](https://arxiv.org/abs/2407.14343); for a disc minus a totally disconnected compact set, Calegari 2004).

**In plain words.** Take a half-plane with one boundary line, and hang infinitely many equal things into it, further and further up: punctures, or handles. A left-ordered group is a group of motions of the line. Hang one thing for each group element, above the place on the line that belongs to this element, and tie each thing with a string that runs straight up to infinity. A group element moves the line, and so it moves the strings, and the things with them. Near the boundary line the motion dies out. The strings stay disjoint and remember everything: that is why the motions multiply as in the group. Such a half-plane is found inside every infinite surface.

**What was known.**

- *Plane minus a Cantor set.* A countable group embeds in its mapping class group exactly if it is circularly orderable: Calegari and Chen, [arXiv:1907.07903](https://arxiv.org/abs/1907.07903), Theorem 5.1. That all countable left-ordered groups fit into this group is remarked without proof in Calegari's blog post *Mapping class groups: the next generation* (2014).
- *Infinite genus, no planar ends, self-similar space of ends.* Every countable group embeds: Aougab, Patel and Vlamis, [arXiv:2007.01982](https://arxiv.org/abs/2007.01982).
- *Particular groups in all infinite surfaces.* Lanier and Loving, [arXiv:1904.10060](https://arxiv.org/abs/1904.10060), find the wreath product `Z wr Z` in `Map(S)` for every `S` of infinite type without boundary, and show that every countable group lies in some big mapping class group. Allcock, [arXiv:2012.01310](https://arxiv.org/abs/2012.01310), finds in every `Map(S)` as above a finitely generated group, depending on `S`, that is an extension of Grigorchuk's group with abelian kernel, and so refutes the Tits alternative. The division into three cases that we use is theirs. Abbott, Hoganson, Loving, Patel and Skipper, [arXiv:2109.05976](https://arxiv.org/abs/2109.05976), embed right-angled Artin groups, wreath products and Baumslag-Solitar groups for many surfaces.
- *Open problem list.* Chandran, Patel and Vlamis, *Infinite-type surfaces and mapping class groups: open problems*, Question 2.6: does the mapping class group of an infinite-genus surface with no planar ends contain every countable group? The theorem gives all left-orderable ones. It does not answer the question.

We found no earlier statement of the theorem for general surfaces of infinite type (searched on 16 December 2026: this repository, the web and arXiv with the words left-orderable, countable subgroup, infinite type, big mapping class group; the papers above in full text for "orderable" and "countable group").

**Status.** Proved in `left-orderable-groups-act-on-all-infinite-surfaces-proof`. One fresh AI agent of the project read it, found it correct and asked for more detail in two places; the added sentences were not read again. No human expert has read it.
