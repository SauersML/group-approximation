---
rg: 2
id: infinite-graphs-finite-type-or-everything
kind: claim
root: true
title: "The mapping class group of a locally finite graph is residually finite if the graph has finite type, and otherwise it contains all permutations of an infinite set"
distinct_from:
  mapping-class-groups-imitable-iff-finite-type: "That is the theorem for surfaces. There some surfaces of infinite type carry only left-orderable groups; for graphs nothing lies between finite type and all countable groups."
---

`X` is a connected locally finite graph. `Map(X)` is the group of proper homotopy equivalences of `X` up to proper homotopy (Algom-Kfir and Bestvina, [arXiv:2109.06908](https://arxiv.org/abs/2109.06908)), a "big `Out(F_n)`". It is a Polish group. `PMap(X)` is the subgroup that fixes every end. The *rank* of `X` is the rank of its fundamental group. `X` has *finite type* if its rank and its number of ends are finite. `Sym(N)` is the group of all permutations of the natural numbers with the topology of pointwise convergence.

**Theorem.** Exactly one of the following holds.

1. `X` has finite type. Then `Map(X)` is countable and residually finite.
2. `X` has infinite type. Then `Map(X)` contains a closed subgroup that is isomorphic to `Sym(N)` as a topological group.

For `PMap(X)` the same holds with "finite rank" in the place of "finite type".

**Corollary 1.** The following are equivalent: `X` has finite type; `Map(X)` is residually finite; every countable subgroup of `Map(X)` is sofic; every countable subgroup of `Map(X)` is hyperlinear; some countable group does not embed in `Map(X)`. The same holds for `PMap(X)` with "finite rank".

**Corollary 2.** If `X` has infinite type, then the closed subgroups of `Map(X)` are, up to isomorphism of topological groups, exactly the non-archimedean Polish groups. In particular, for any two graphs of infinite type each of the two mapping class groups is isomorphic, as a topological group, to a closed subgroup of the other. Every countable group is a closed discrete subgroup of each of them.

**In plain words.** Hang infinitely many loops on a line that runs to infinity, or let infinitely many equal branches of a tree run to one end. In a surface, things that change places have to go around each other, and this leaves a trace, a braid. In a graph, up to homotopy, they pass through each other and leave no trace. So all permutations of the loops, or of the branches, act. And every countable group is a group of permutations of a countable set, namely of itself. So an infinite graph is either so small that finite groups see all its symmetries, or it has all countable groups as symmetries.

**Compare with surfaces.** `mapping-class-groups-imitable-iff-finite-type` says: all countable groups of symmetries of a surface can be imitated by finite permutations exactly if the surface has finite type. The same is true for graphs. But a surface with boundary, kept fixed, carries only left-orderable groups (`left-orderable-groups-act-on-all-infinite-surfaces`), and for the ladder we do not know whether it carries all countable groups. For graphs both restrictions disappear.

**What was known.** That `PMap(X)` is residually finite exactly for finite rank, and that `PMap(X)` for infinite rank and `Map(X)` for infinite type contain Grigorchuk's group and violate the Tits alternative: Domat, Hoganson and Kwak, *Generating sets and algebraic properties of pure mapping class groups of infinite graphs*, Ann. H. Lebesgue 8 (2025), [arXiv:2309.07885](https://arxiv.org/abs/2309.07885), Theorems `thm:PMapRF`, `thm:TA` and `thm:Grigorchuck` and Corollary `cor:FullMapTA` of the source. For a tree, `Map(X)` is the group of homeomorphisms of the space of ends (Algom-Kfir and Bestvina); they also use that small open subgroups contain all finitely supported permutations of infinitely many isolated ends, or all homeomorphisms of a Cantor set of ends. That these groups are non-archimedean is theirs. For many surfaces it is known that every countable group is a discrete subgroup of the mapping class group (Aougab, Patel and Vlamis). The construction with permuted loops is close to what Domat, Hoganson and Kwak do with trees of loops; the finitely supported permutations of loops appear in *Asymptotically rigid mapping class groups of infinite graphs*, [arXiv:2508.21264](https://arxiv.org/abs/2508.21264). We found no place where all permutations, all countable groups, universality, or soficity are stated (searched on 16 December 2026: this repository, the web, arXiv; full text of the papers named here and of arXiv:2201.02559, 2407.07976, 2410.06531, 2410.20877, 2506.06538v3, 2512.12033 for "symmetric group", "every countable", "question"). The proof is short, and experts may regard it as known.

**Status.** Proved in `infinite-graphs-finite-type-or-everything-proof`, and read by one fresh AI agent, no human referee. The theorem, Corollary 2 and the equivalence of the first, second and fifth statement of Corollary 1 rest on published results only. The two statements about sofic and hyperlinear groups also use that a countable group that is not hyperlinear exists, here `left-orderable-group-that-is-not-hyperlinear`.
