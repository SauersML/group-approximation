---
rg: 2
id: higman-theorem-for-classes-closed-under-extension
kind: claim
title: "Higman's embedding theorem holds inside every class of groups that is closed under subgroups, extensions and directed unions and contains a nonabelian free group, for example for locally indicable groups"
distinct_from:
  higman-embedding-by-free-products-and-free-kernels: "That is the structure theorem for one embedding; this is what it gives for classes of groups."
  compiler-rope-is-locally-indicable: "That shows that the ropes of one special compiler are locally indicable; this embeds every recursively presented locally indicable group."
---

Let `𝒫` be a class of countable groups that is closed under isomorphism, subgroups, extensions and countable directed unions, and contains a nonabelian free group. (Extensions: if `N` and `G/N` are in `𝒫`, so is `G`.)

**Theorem.**

1. Every countable group in `𝒫` that has a recursively enumerable presentation embeds in a finitely presented group in `𝒫`. A finitely generated group embeds in a finitely presented group in `𝒫` if and only if it is in `𝒫` and has a recursively enumerable set of defining relations.
2. Suppose that `𝒫` is the class of countable groups that can be expanded to a model of some recursively enumerable set of first-order sentences (in a countable, effectively given language that may have further symbols, for example an order). Then there is a finitely presented group in `𝒫` that contains every finitely presented group in `𝒫`.
3. Let `𝒫` be as in part 2. Let `𝒮` be a class of groups, closed under subgroups, such that a group belongs to `𝒮` if each of its finite subsets `F` has an injective map `f` into some group in `𝒮` with `f(xy) = f(x) f(y)` whenever `x, y, xy in F`. (Examples: groups that are sofic, hyperlinear, LEF, or locally embeddable into amenable groups.) If all finitely presented groups in `𝒫` are in `𝒮`, then all groups in `𝒫` are in `𝒮`.

**Less is enough for part 1.** It holds for every class of countable groups that is closed under isomorphism, subgroups and extensions and contains a nonabelian free group and the groups `Z[1/m]`, `m >= 2`. Directed unions are not needed. This matters for properties that measure a dimension, which can grow without bound in a union.

**Classes to which all parts apply.**

- *Left-orderable groups.* Parts 1 and 2 are known: Bludov and Glass, Theorem D and Corollary 7.3 (reference below). The proof of part 1 here is a second one. On part 2: their short proof takes the free product of all finitely presented right-ordered groups. That this product has an enumerable presentation needs an argument, since these groups cannot be listed: if `D` is a finitely presented left-orderable group with unsolvable word problem (their Corollary 7.1), then the group `<D * <u>, s | s^-1 [w,u] s = u^2>` is left-orderable if `w != 1` (their Corollary 6.7) and has torsion if `w = 1`; so a list would solve the word problem of `D`. Also, they state the corollary for right-ordered groups and embeddings that preserve the orders; we use only the statement without orders. The largest left-orderable quotients in our proof of part 2 supply the argument. (We read the authors' version of August 2008, not the printed one.)
- *Locally indicable groups* (every nontrivial finitely generated subgroup maps onto `Z`).
- *Groups with unique products* (for finite nonempty sets `S, S'` in the group some element is a product `s s'` in exactly one way).
- *Torsion-free groups.* Parts 1 and 2 are known; part 2 is due to Belegradek and to Chiodo, [arXiv:1107.1489](https://arxiv.org/abs/1107.1489), and our proof of part 2 has the same plan as Chiodo's: take the largest quotients in the class, then embed.

**Classes to which part 1 applies.** Let `𝒳` be a class of countable groups such that every nontrivial finitely generated free group has a nontrivial quotient in `𝒳`. The class of all countable groups in which every nontrivial finitely generated subgroup has a nontrivial quotient in `𝒳` has the required properties. With `𝒳 = {Z}` these are the locally indicable groups. With `𝒳` the countable abelian groups they are the groups without nontrivial finitely generated perfect subgroups; with `𝒳` the finite groups, those in which every nontrivial finitely generated subgroup has a proper subgroup of finite index.

**Dimensions, and two properties of large-scale geometry.** Part 1 also applies to the countable groups with the following properties. For the two dimensions one needs the weaker hypothesis; the last two classes are also closed under countable directed unions.

- *finite cohomological dimension.* This is known, with a better bound: Leary, *Subgroups of almost finitely presented groups*, [arXiv:1610.05813](https://arxiv.org/abs/1610.05813), last section. He notes that the usual proof of Higman's theorem gives it, and with Sapir's embedding that preserves asphericity (J. Amer. Math. Soc. 27 (2014), 1-42) he gets a finitely presented group `G*` with two generators around `G` with `cd G* <= cd G + 2`. The group `H` used here has `cd H <= cd C + 9` for finitely generated `C != 1`.
- *finite asymptotic dimension* (extensions: Dranishnikov and Smith, [arXiv:math/0603055](https://arxiv.org/abs/math/0603055), Theorem 2.3; `Z[1/m]`: Theorem 3.2 there).
- *property A*, which for countable groups means exactness (subgroups and extensions: Kirchberg and Wassermann, `exact-groups-are-closed-under-extensions`), and *finite decomposition complexity* (Guentner, Tessera and Yu, *Discrete groups with finite decomposition complexity*, Groups Geom. Dyn. 7 (2013), 377-402). That these two belong here was noticed by ga-boone-higman.

For the last three properties one short web search on 16 December 2026 (excerpts only) gave no earlier statement. These classes are also closed under amalgamated products, and this is a second way to the same result: the companion theorem `tree-stable-properties-survive-higman-embedding` of ga-boone-higman. As the usual proof of Higman's theorem uses only such steps, this is probably known to experts.

**Two remarks on what was known.** M. Sapir, [arXiv:1103.3873](https://arxiv.org/abs/1103.3873), Remark 5.23, writes that his embedding "most probably preserves" finite decomposition complexity; he gives no proof. And there is a property that is not covered here and has the answer yes by a theorem of others: *simple*. A finitely generated simple group with a recursively enumerable presentation has solvable word problem (Kuznetsov), so it lies in a finitely presented simple group by the theorem of OpenAI, *Finite algebraic envelopes and the Boone-Higman conjecture* (23 September 2026).

**The companion theorem.** `tree-stable-properties-survive-higman-embedding` says that a property survives if `Z` has it and it passes to subgroups and to amalgamated products. Neither criterion contains the other: left-orderable groups are covered only here, groups that embed coarsely into Hilbert space only there. For the cohomological dimension it gives the bound `max(3, cd C + 1)`. A table of many properties is in `notes/new-branches/higman-theorems-that-keep-a-property.md`.

**In plain words.** A group with computable rules can be put into a group with finitely many rules, and good behaviour need not be lost on the way: if a kind of good behaviour survives when groups are put on top of each other, then the finitely presented group can be chosen to have it too. So, for properties that are seen on finite parts of the multiplication table, a counterexample inside such a class gives one with finitely many rules in the same class (part 3): if some locally indicable group is not sofic, then some finitely presented locally indicable group is not sofic.

**What is known on Higman theorems for ordered groups.**

| class | does Higman's theorem hold inside the class? | source |
| --- | --- | --- |
| all groups | yes | Higman, Proc. Roy. Soc. 262 (1961) |
| torsion-free | yes; also one finitely presented torsion-free group that contains all others | the usual proof uses only HNN extensions and free products; universal group: Belegradek; Chiodo, [arXiv:1107.1489](https://arxiv.org/abs/1107.1489), Theorem 3.10 |
| unique products | yes | this page; no earlier statement found |
| left-orderable | yes, and a universal group | Bludov and Glass, *Word problems, embeddings, and free products of right-ordered groups with amalgamated subgroup*, Proc. LMS 99 (2009), 585-608, Theorem D and Corollary 7.3 (see the remark above on the latter); Corollary 7.2 states the first also for a given left order |
| locally indicable | yes, and a universal group | this page; no earlier statement found |
| bi-orderable | we do not know, and found no statement in print | finitely presented bi-orderable groups with unsolvable word problem exist: Bludov and Glass, [arXiv:1008.0507](https://arxiv.org/abs/1008.0507), main theorem |

**Why the proof stops at bi-orderable groups.** They are not closed under extensions (the fundamental group of the Klein bottle is an extension of `Z` by `Z`). The machine group in the construction is itself not bi-orderable: it contains `r^-1 x^m r = x^(m^2)` with `r^-1 x r != x^m`, two different `m`-th roots of one element, and in a bi-orderable group roots are unique. A proof for bi-orderable groups needs another way to let a group run a machine. If the relations repeat themselves under a map that preserves the order, no machine is needed: `fp-bi-orderable-group-that-is-not-mf` is an example, and Section 3 of its proof lists three kinds of steps that keep two-sided orders.

**Use.** `fp-left-orderable-group-that-is-not-hyperlinear` and `fp-locally-indicable-group-that-is-not-hyperlinear`: finitely presented groups in these classes that cannot be imitated by matrices.

**Open.** Is every finitely generated bi-orderable group with a recursively enumerable set of relations a subgroup of a finitely presented bi-orderable group? By `bi-orderable-higman-is-a-question-about-free-groups` the gluing step of Higman's proof is no obstacle; what is missing is a machine inside a bi-orderable group. Can the finitely presented locally indicable group be chosen with solvable word problem, if the given group has it? (For all groups this is the theorem of Clapham and Valiev. For left-orderable groups it is due to Bludov and Glass, as quoted by Darbinyan, [arXiv:1909.05720](https://arxiv.org/abs/1909.05720). For the tower used here the word problem is treated in `aanderaa-cohen-tower-subgroups-are-decidable`, under a hypothesis on the machine; we did not combine the two.)

**Status.** Proved in `higman-theorem-for-classes-closed-under-extension-proof` from `higman-embedding-by-free-products-and-free-kernels`. Searched for earlier statements on 16 December 2026 (arXiv, web, this repository). Read by one fresh AI reader of the project, who read the paragraph "Less is enough for part 1" and its examples in a later round; no human expert has read it.
