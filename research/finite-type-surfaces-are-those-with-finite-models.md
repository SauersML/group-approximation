---
rg: 2
id: finite-type-surfaces-are-those-with-finite-models
kind: claim
title: "A surface is of finite type exactly if every countable group of its mapping classes is sofic; and compactly supported mapping classes of a surface of infinite genus die in every group with finite models"
distinct_from:
  big-groups-have-no-maps-to-hyperlinear-groups: "That page is about Sym(N), unitary groups and other groups that contain all countable groups; the groups here need not contain torsion and can have nontrivial abelian quotients."
---

Conventions as in `countable-groups-on-infinite-surfaces-with-a-hole`. Surfaces are connected and oriented, and in this page their boundary is empty or consists of finitely many circles. A group is called *locally hyperlinear* if all its countable subgroups are hyperlinear.

**Theorem 1.** For such a surface `S` the following are equivalent.

1. `S` has finite type.
2. `Map(S)` is residually finite.
3. Every countable subgroup of `Map(S)` is sofic.
4. Every countable subgroup of `Map(S)` is hyperlinear.

If `S` has infinite type, then `Map(S)` contains even a finitely generated simple left-orderable group that is not hyperlinear.

**Theorem 2.** Let `S` have infinite genus, and let `phi` be a homomorphism, not assumed continuous, from `Map(S)` to a locally hyperlinear group. Then `phi` is trivial on every mapping class with compact support.

**In plain words.** The symmetries of a finite surface can be told apart by finite groups. On an infinite surface there are always finitely many symmetries that together cannot be imitated by permutations or matrices of finite size, not even approximately on average. And whatever only happens in a bounded part of a surface with infinitely many handles is invisible for all groups that can be imitated: finite groups, compact groups, groups of matrices over a field, ultraproducts of finite permutation groups.

**What was known.** The equivalence of 1 and 2 is due to Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), Theorem 3. They also show that for infinite genus the group of mapping classes with compact support has no finite quotients (Proposition 4.6); this contains Theorem 2 for finite targets. For compact groups and complex matrices Theorem 2 follows quickly from the theorem that a mapping class group of finite type and genus `g >= 3` has only trivial homomorphisms to `GL(n,C)` for `n < 2g` (Franks and Handel, [arXiv:1102.4584](https://arxiv.org/abs/1102.4584); Korkmaz, [arXiv:1104.4816](https://arxiv.org/abs/1104.4816)). For surfaces of infinite genus without planar ends and with self-similar end space, `Map(S)` contains every countable group (Aougab, Patel and Vlamis, [arXiv:2007.01982](https://arxiv.org/abs/2007.01982), Corollary 1.3), so there 3 and 4 fail as soon as one knows a group that is not sofic or not hyperlinear. We found no source for the rest: that 3 and 4 fail for every infinite surface, also for those with torsion-free mapping class group, and Theorem 2 for all locally hyperlinear targets.

**Limits.** `Map(S)` can have nontrivial homomorphisms to abelian groups, which are hyperlinear: for the surface with one end and infinite genus see Domat, with an appendix by Domat and Dickmann, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929). So Theorem 2 does not extend to all mapping classes. It is also a statement about homomorphisms defined on all of `Map(S)`: the group of mapping classes with compact support alone is a union of residually finite groups, so it is sofic itself. For finite targets the proof of Theorem 2 needs no group without finite models, see the remark at its end.

**Status.** Proved in `finite-type-surfaces-are-those-with-finite-models-proof` from two pages of this repository: the embedding theorem for left-orderable groups, and `left-orderable-group-that-is-not-hyperlinear`, whose proof has been read by AI agents of the project only. Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader asked for some repairs; they are made, and it has not read the repaired text. The review is in `research-reviews/finite-type-surfaces-are-those-with-finite-models-proof.md`. Searched on 16 December 2026 with WebSearch (big mapping class groups with: sofic, hyperlinear, residually finite, finite-index subgroups): nothing found on sofic or hyperlinear groups of mapping classes of infinite surfaces.
