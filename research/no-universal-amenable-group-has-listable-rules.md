---
rg: 2
id: no-universal-amenable-group-has-listable-rules
kind: claim
title: "A group with listable relations that contains every three-generated residually finite elementary amenable group with solvable word problem contains a free group of rank 2; so no amenable group with listable relations contains all amenable groups with listable relations"
distinct_from:
  recursive-amenable-classes-have-uniform-folner-bounds: "That bounds the Folner functions of recursively presented amenable groups, one recursive bound for each listable class. This speaks about containing groups, uses no Folner functions, and gives a free subgroup in every host."
  amenable-boone-higman: "That asks for a finitely presented simple amenable host for each amenable group with solvable word problem. This shows that one host with listable relations can never serve for all of them."
  no-universal-lef-group-has-listable-rules: "That is about LEF hosts and finitely presented residually finite groups, and uses machine groups. This is about hosts without free subgroups and uses only finite groups and shifts."
---

**The question.** Olshanskii and Osin ask whether every recursively presented countable amenable group embeds in a finitely presented amenable group (arXiv:1202.6437, Problem 1.7). Higman's theorem without the word "amenable" even gives one finitely presented group that contains all recursively presented groups. Can one amenable group with listable relations contain all the others?

A group is *recursively presented* if it has a presentation, with finitely or countably many generators, whose relations can be listed by a program.

**Theorem.** Let `U` be a recursively presented group that contains no free group of rank 2. Then there is a group `A` that does not embed in `U`, such that

* `A` has three generators and solvable word problem;
* `A` is residually finite;
* `A` is elementary amenable: it is an extension of a directed union of finite-by-abelian groups by `Z`.

**Corollary.**

1. A recursively presented group that contains all recursively presented amenable groups contains a free group of rank 2, so it is not amenable.
2. No program lists recursively presented amenable groups in such a way that every group `A` as above embeds in a group on the list.
3. No program lists finitely presented amenable groups in such a way that every recursively presented amenable group embeds in a group on the list. So if the answer to Problem 1.7 is yes, the hosts cannot all be taken from a listable family of amenable groups.

For 2, the direct sum of the groups on the list would be recursively presented and amenable. 3 is a special case of 2.

**What it means.** Without the condition on the relations there is no obstacle: the direct sum of all recursively presented amenable groups is a countable amenable group, and every countable amenable group embeds in a finitely generated amenable group (Olshanskii and Osin, the same paper, Corollary 1.3). So there is a finitely generated amenable group that contains all recursively presented amenable groups, but no program can list its rules. Whoever writes down enough rules to contain all the groups `A` has written down a free group of rank 2.

If one drops the word "recursively presented" altogether, no countable amenable group contains all countable amenable groups. Olshanskii and Osin prove more (Remark 4.5): in the class of amenable groups no group has all countable groups of the class as subgroups of its quotients.

**The idea.** A pair of elements `u, v` in `U` that is not a basis of a free group of rank 2 must satisfy some equation `w(u,v) = 1`, and a program that lists the relations of `U` will find it. Since a free group is residually finite, there is a finite group `Q` with two generators that violates just this equation. The group `A` is made of such finite groups, one for each possible way to send its three generators to `U`. A shift with well chosen offsets makes it possible to reach each of the finite groups with words in only three generators.

**Relation to Folner functions.** A weaker form of the corollary, without the free group, can probably also be obtained from known results: finitely generated recursively presented amenable groups have recursively bounded Folner functions, with one bound for each listable class (Cavaleri, arXiv:1703.04133, Theorem 3.1 and Corollary 3.6), and amenable groups with very fast growing Folner functions exist (Erschler; Gromov; Olshanskii and Osin, Corollary 1.5; Brieussel and Zheng). We did not check whether the groups in those papers have solvable word problem. The groups `A` belong to a type used by Brieussel and Zheng (diagonal products of lamplighter groups).

Searched on 2026-12-16: this repository, and the web (built-in search, two queries on universal amenable groups; excerpts only). We found no earlier statement of the theorem.

**Who can use this.** Anyone who works on Problem 1.7: a positive answer needs finitely presented amenable groups that are contained in no listable family of amenable groups. In particular one universal host cannot give it. This is different from what happens for all groups and for torsion-free groups.
