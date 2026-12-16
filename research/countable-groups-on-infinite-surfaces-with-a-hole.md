---
rg: 2
id: countable-groups-on-infinite-surfaces-with-a-hole
kind: claim
title: "On every infinite surface with a hole live the same countable groups, those that act on the line; with one puncture and one end of infinite genus, those that act on the circle"
artifacts:
  - research/artifacts/infinite-surfaces/hole.svg
---

![Three infinite surfaces with one end. Without a mark all countable groups live on it, with a puncture those that act on the circle, with a hole those that act on the line](artifacts/infinite-surfaces/hole.svg)

**Conventions.** A surface is connected, oriented and second countable. `Map(S)` is the group of orientation-preserving homeomorphisms of `S` that fix the boundary pointwise, up to isotopies that fix the boundary pointwise. `S` has *infinite type* if its fundamental group is not finitely generated. We call `S` *big* if it has infinite type and its boundary is empty or consists of finitely many circles. "`G` lives on `S`" means that `G` is isomorphic to a subgroup of `Map(S)`. A countable group is left-orderable exactly if it acts faithfully on the line by increasing homeomorphisms, and circularly orderable exactly if it acts faithfully on the circle by orientation-preserving homeomorphisms.

**Theorem.** Let `G` be a countable group.

1. If `G` is left-orderable, then `G` lives on every big surface `S`. More precisely, `G` acts on `S` by homeomorphisms that are the identity outside a closed half-plane with infinitely many handles, punctures or Cantor sets of punctures in it, and no element except 1 is isotopic to the identity.
2. Let `S` be a big surface with at least one boundary circle. Then `G` lives on `S` if and only if `G` is left-orderable. So all these surfaces, whatever their genus and their ends, have the same countable groups of mapping classes.
3. Let `L` be the surface of infinite genus with one end (the Loch Ness monster), and `L*` the same surface with one puncture. Then `G` lives on `L*` if and only if `G` is circularly orderable.
4. If `G` is circularly orderable, then `G` lives on the plane minus the integers.

For comparison: on `L` itself every countable group lives (Aougab, Patel and Vlamis, [arXiv:2007.01982](https://arxiv.org/abs/2007.01982), Corollary 1.3; short proof by Krifka and Spriano, [arXiv:2201.10378](https://arxiv.org/abs/2201.10378), Theorem 1.1). So one mark on the monster leaves the groups of the circle, and one hole leaves the groups of the line.

**What was known.**

- *The upper bounds are not ours.* Mapping class groups of surfaces of infinite type with a boundary circle are left-orderable: Feller, Hubbard and Turner, [arXiv:2308.06214v2](https://arxiv.org/abs/2308.06214), Proposition 33, who say that experts knew it from Calegari's method; another proof is in Kumar, Sanghi and Singh, [arXiv:2407.14343](https://arxiv.org/abs/2407.14343), Theorem 3.6. The mapping classes that fix an isolated planar end form a circularly orderable group: Corollary 35 of Feller, Hubbard and Turner; it follows from the action on a circle in Bavard and Walker, [arXiv:1806.10272](https://arxiv.org/abs/1806.10272), Lemma 5.5.1.
- *The model for the lower bound* is Calegari and Chen, [arXiv:1907.07903v4](https://arxiv.org/abs/1907.07903), Theorem 5.1: exactly the circularly orderable countable groups live on the plane minus a Cantor set. They suspend an action on the circle. We do the same and then glue a half-plane to each of infinitely many arcs; this makes room for handles or single punctures.
- *Particular groups on all big surfaces.* Lanier and Loving, [arXiv:1904.10060](https://arxiv.org/abs/1904.10060), Theorem 4: the restricted wreath product of `Z` with `Z` (no boundary). Allcock, [arXiv:2012.01310](https://arxiv.org/abs/2012.01310), Theorem 1.1 and Corollary 1.2: an extension of Grigorchuk's group with abelian kernel, so that the Tits alternative fails. Part 1 gives this last fact again, with Thompson's group `F`: it is left-orderable, has no nonabelian free subgroup and is not virtually solvable.
- *The question.* Chandran, Patel and Vlamis, [Infinite-type surfaces and mapping class groups: open problems](https://www.patelp.com/uploads/2/5/7/9/25792573/inftypeproblems.pdf), Question 2.6: "Does the mapping class group of an infinite-genus surface with no planar ends contain every countable group?" We do **not** answer it: their surfaces have no puncture and no hole. The theorem treats the surfaces next to it.

**The condition on the boundary is needed.** Let `S` be the plane minus infinitely many open discs that have disjoint closures and leave every compact set. Then `Map(S)` is residually finite, so it does not contain, for example, an infinite simple left-orderable group. Reason: every mapping class fixes all boundary circles. Fill all but the first `n >= 2` holes. This gives homomorphisms to mapping class groups of finite type, which are residually finite. A class in all the kernels fixes every closed curve up to isotopy, because a curve and its image lie in a large disc and the holes outside this disc do not matter; hence it is a product of twists about boundary circles, and these are seen as soon as the circle is not filled.

**What stays open.**

- Is every countable group that lives on the plane minus the integers circularly orderable? The mapping classes that fix one of the integers form a circularly orderable group, but this subgroup has infinite index.
- Which countable groups live on a surface of infinite genus with three ends and no punctures?

**Status.** Proved in `countable-groups-on-infinite-surfaces-with-a-hole-proof`. Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader asked for some repairs; they are made, and it has not read the repaired text. The review is in `research-reviews/countable-groups-on-infinite-surfaces-with-a-hole-proof.md`. Searched on 16 December 2026 with WebSearch (mapping class groups of infinite-type surfaces with: left-orderable, circularly orderable, countable subgroups, Thompson's group, Loch Ness monster, boundary, punctures) and in the papers named above: we found no earlier statement of parts 1 to 4. The problem list of the American Institute of Mathematics on surfaces of infinite type could not be opened (expired certificate), so we do not know whether the question is there.
