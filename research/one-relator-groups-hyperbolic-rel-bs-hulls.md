---
rg: 2
id: one-relator-groups-hyperbolic-rel-bs-hulls
kind: claim
title: "A torsion-free one-relator group is hyperbolic relative to the least malnormal family that carries its Baumslag-Solitar subgroups (Kharlampovich and Miasnikov)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Olga Kharlampovich and Alexei Miasnikov, [*Relative hyperbolicity of one-relator groups, and their Baumslag–Solitar subgroups*](https://arxiv.org/abs/2612.24512), arXiv 2612.24512v1, 15 December 2026, Theorems A, B, C and 4.1.

**Statement.** Let `G` be a finitely generated torsion-free one-relator group, and let `M(G)` be the least malnormal family of subgroups such that every Baumslag–Solitar subgroup of `G`, `Z^2` included, lies in a member.
1. `M(G)` has finitely many conjugacy classes, its members are finitely generated, and `G` is hyperbolic relative to `M(G)`. Every relatively hyperbolic structure on `G` carries this one.
2. Every Magnus subgroup is relatively quasiconvex for every relatively hyperbolic structure on `G`.
3. If the maximal abelian subgroups of `G` are malnormal (CSA), then `G` is toral relatively hyperbolic, and its Magnus subgroups are undistorted.
4. If the relator has primitivity rank two, `G` is hyperbolic relative to its `w`-subgroup.

**The question it answers.** Part 4 is Conjecture 1.12 of a paper of Louder and Wilton, as the authors say. If there are no Baumslag–Solitar subgroups, part 1 gives Gersten's conjecture again; the first proof they cite is the preprint of OpenAI, see `one-relator-groups-without-bs-are-hyperbolic`.

**What it gives us.** For torsion-free one-relator groups with Baumslag–Solitar subgroups there is now a smallest relatively hyperbolic structure. It can be trivial: for a Baumslag–Solitar group `M(G)` is just `{G}`, and then part 1 says only that the group has no relatively hyperbolic structure with all peripheral subgroups proper. Outside the CSA case the peripheral groups are described only as the least malnormal family. Part 4 says nothing for two generators, because the `w`-subgroup is then all of `G`. Primitivity rank two was the case that mattered for soficity (`nonsofic-one-relator-relator-has-primitivity-rank-two`); that question is answered by another preprint, by which every one-relator group is sofic (`one-relator-groups-sofic`).
