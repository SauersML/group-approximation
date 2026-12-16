---
rg: 2
id: higman-embedding-by-free-products-and-free-kernels
kind: claim
title: "Higman's embedding costs only a free product of copies of the group, five free groups and one metabelian group"
distinct_from:
  aanderaa-cohen-tower-subgroups-are-decidable: "That decides membership in the associated subgroups of the same tower; this describes the finitely presented group as an iterated extension."
  compiler-rope-is-locally-indicable: "That treats the ropes of one special compiler; this treats Higman's theorem for every recursively presented group."
---

**Theorem.** Let `C` be a finitely generated group with a recursively enumerable set of defining relations. There are a finitely presented group `H` that contains `C`, an integer `m >= 2`, and normal subgroups

    1 <= N_0 <= N_1 <= N_2 <= N_3 <= N_4 <= N_5 <= H

of `H` such that

- `N_0` is the normal closure of `C` in `H`, and it is a free product of conjugates of `C`;
- `N_1/N_0`, `N_2/N_1`, `N_3/N_2`, `N_4/N_3` and `N_5/N_4` are free groups;
- `H/N_5` is `Z[1/m]^2 x| Z^2`, where `(a,b)` in `Z^2` acts on `Z[1/m]^2` as the diagonal matrix with entries `m^a, m^b`.

**In plain words.** Higman's theorem puts a group that is described by an infinite but computable list of rules into a group that is described by finitely many rules. The big group is made with gluing steps, and gluing can destroy good properties. The theorem says that nothing bad can happen to a property that free groups and the small affine group have, and that survives two operations: taking free products, and putting one group on top of another (extensions). The big group is, from the bottom to the top: many free copies of `C`, then five free groups, then one small explicit group of affine maps.

**For students.** The idea of the construction, with a small example that can be checked by hand (four rules that know the powers of 2): [How to hide any computable list inside finitely many rules](../notes/hide-a-list-in-finitely-many-rules.md).

**Use.** Every class of groups that is closed under subgroups, extensions and directed unions and contains a nonabelian free group has its own Higman theorem: `higman-theorem-for-classes-closed-under-extension`. This covers left-orderable groups (known, Bludov and Glass), locally indicable groups and groups with unique products.

**Whose construction it is.** The group `H` is the group `H_3` of Aanderaa and Cohen, *Modular machines and the Higman-Clapham-Valiev embedding theorem* (Word Problems II, 1980), in the form given by Cohen, *Combinatorial group theory: a topological approach*, and by Chiodo and Vyas, *Torsion, torsion length and finitely presented groups*, [arXiv:1604.03788](https://arxiv.org/abs/1604.03788), Sections 3 and 4. The proof of the first lemma of Section 4 of Chiodo and Vyas shows that the normal closure of any subset of `C` meets the associated subgroups of the last two steps trivially; the statement on `N_0` follows from it at once. What we add is the description of `H/N_0`. We found no earlier statement of the theorem (search on 16 December 2026: arXiv, web, this repository).

**Status.** Proved in `higman-embedding-by-free-products-and-free-kernels-proof`, which is complete up to standard facts on HNN extensions and trees. Read by one fresh AI reader of the project; no human expert has read it.

**What it does not give.** The word problem of `H` is not treated here. The class of bi-orderable groups is not closed under extensions, and the group `H` is never bi-orderable; see the table in `higman-theorem-for-classes-closed-under-extension`.
