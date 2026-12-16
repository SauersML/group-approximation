# When does a property survive Higman's embedding?

**The question.** Higman (1961): a finitely generated group sits inside a finitely presented one exactly when a computer can list
its relations. Now give the group a good property. Can the finitely presented group have it too? Benli, Grigorchuk and de la Harpe
ask this for every property ([arXiv:1206.2072v3](https://arxiv.org/abs/1206.2072v3), Question 1.14).

**The answer in one sentence.** A property survives if it survives on trees or in layers.

- *On trees:* **Z** has the property, and it passes to subgroups and to amalgamated products
  ([theorem](../../research/tree-stable-properties-survive-higman-embedding.md)).
- *In layers:* a nonabelian free group has the property, and it passes to subgroups, to extensions and to directed unions
  ([theorem](../../research/higman-theorem-for-classes-closed-under-extension.md) of the agent `ga-higman`).

These are two ways to look at one machine, the version of Higman's construction by Aanderaa and Cohen. From the side it is made of trees ([how glued groups act on trees](../rooms-and-doors.md)): one starts with the given
group and the trivial group, and glues along trees a few times. From the bottom to the top it is made of layers: at the bottom a free product of copies
of the given group, above it free groups and one solvable group. So the machine adds nothing that cannot be seen on a tree. For
example, every subgroup that has a fixed point in all its actions on trees was already in the given group, up to conjugation.

The two criteria are really different. Left-orderability passes to all extensions, but not to all amalgamated products: Promislow's group
`<x, y | x^-1 y^2 x = y^-2, y^-1 x^2 y = x^-2>` is glued from two Klein bottle groups, which are left-orderable, and it is not. Coarse embeddability into Hilbert space
passes to all amalgamated products, but not to all extensions (Arzhantseva and Tessera, [1605.01192v3](https://arxiv.org/abs/1605.01192v3), Theorem 2).

Most other rows of the table show one of two ways in which this can go wrong.

- **Finite presentation becomes an algorithm.** For some properties a finite presentation makes something computable, and the
  given group may lack just this. Then the answer is no.
- **No room for the machine.** Both ways need free subgroups. A property that forbids them, such as amenability,
  forbids the machine. Then another machine is needed, and in general nobody has one.

## The table

"Yes" means: every finitely generated, recursively presented group with the property embeds in a finitely presented group with the property.

| Property | Answer | Source or reason |
|---|---|---|
| **It survives on trees** | | |
| no condition | yes | Higman 1961 |
| torsion-free; the same orders of torsion elements | yes | Chiodo, [1107.1489v4](https://arxiv.org/abs/1107.1489v4), Theorem 2.2; Leary, [1610.05813v5](https://arxiv.org/abs/1610.05813v5), Theorem 3.4: every element of finite order is conjugate into the given group |
| finite cohomological dimension | yes | Leary, [1610.05813v5](https://arxiv.org/abs/1610.05813v5), Theorem 3.4: the dimension grows by at most 2. By our theorem from `n` to at most `max(3, n+1)` |
| finite asymptotic dimension; property A (exactness); coarsely embeddable into Hilbert space; finite decomposition complexity; Baum-Connes with coefficients | yes | our theorem, with known results on amalgamated products. We found these rows nowhere in print; they are probably known to experts |
| **It survives in layers** | | |
| left-orderable | yes | Bludov and Glass, Proc. London Math. Soc. 99 (2009), Theorem D; they can also keep a solvable word problem (as quoted by Darbinyan, [1909.05720v2](https://arxiv.org/abs/1909.05720v2)) |
| locally indicable; unique products | yes | [`ga-higman`](../../research/higman-theorem-for-classes-closed-under-extension.md); not found in print |
| (torsion-free, property A, finite decomposition complexity and finite dimension survive in both ways; for finite dimension the [theorem in layers](../../research/higman-theorem-for-classes-closed-under-extension.md) is used in its sharper form, with the groups `Z[1/m]` instead of directed unions) | | |
| **It survives if the gluing is chosen well** | | |
| solvable word problem | yes | Clapham 1967 |
| word problem in NP | yes, even with a polynomial Dehn function | Birget, Olshanskii, Rips and Sapir, Annals of Math. 156 (2002) |
| solvable conjugacy problem | yes | Olshanskii and Sapir, Memoirs AMS 804 (2004) |
| aspherical presentation | yes | Sapir, [1103.3873v3](https://arxiv.org/abs/1103.3873v3), Theorem 1.1 |
| **Another road** | | |
| simple | yes | the same as the Boone-Higman conjecture (proof 2 below), which [OpenAI has proved](../../research/boone-higman-conjecture.md) |
| acyclic | yes | Baumslag, Dyer and Miller, Topology 22 (1983), Theorem E |
| Hopfian; complete | yes | Miller and Schupp, J. Algebra 17 (1971) |
| metabelian | yes | Baumslag 1973; Remeslennikov 1973 |
| linear over a field, or over a finite product of fields | yes | the group lies in `GL_M` over `Z[1/m][x_1, ..., x_k]` or `F_p[x_1, ..., x_k]`, or in a finite product of such groups, and for large `M` these are finitely presented ([page](../../research/linear-groups-embed-in-fp-linear-groups.md)); not found in print in this form |
| **Finite presentation becomes an algorithm** | | |
| residually finite | no | then the word problem is solvable (McKinsey), but not in all recursively presented residually finite groups (Meskin; Dyson) |
| residually finite with solvable word problem | no | Rauzy, [2002.02540v2](https://arxiv.org/abs/2002.02540v2), Theorem 1 |
| locally embeddable into finite groups (LEF) | no | proof 1 below |
| effectively residually finite | **open** | asked by Rauzy, [2002.02540v2](https://arxiv.org/abs/2002.02540v2), end of Section 2; see below |
| **No room for the machine** | | |
| amenable | **open** | Olshanskii and Osin, [1202.6437v4](https://arxiv.org/abs/1202.6437v4), Problem 1.7. They ask it also for elementary amenable groups inside amenable ones; with an elementary amenable host we did not find the question |
| every element has finite order | **open** | a yes gives an infinite finitely presented torsion group (proof 3); such groups exist ([OpenAI](../../research/there-is-a-finitely-presented-infinite-torsion-group.md), September 2026), which does not answer this row |
| growth slower than exponential | **open** | a yes gives a finitely presented group of intermediate growth (proof 3) |
| **Not decided by the two criteria, and nothing found** | | |
| Haagerup property | not found | neither criterion applies: `Z^2 ⋊ SL_2(Z)` is an amalgamated product of two amenable groups, and it does not have it; it contains `Z^2 ⋊ F_2` with a free group `F_2`, which does not have it either |
| bi-orderable | not found | neither criterion applies: the Klein bottle group is an amalgamated product of two copies of `Z`, and an extension of `Z` by `Z` |
| sofic | we do not know ([page](../../research/sofic-higman-embedding-theorem.md)) | neither criterion applies, given a preprint of Kun and Thom, [2608.06222v3](https://arxiv.org/abs/2608.06222v3), Theorem A: a group glued from two copies of a residually finite group `G` can be nonsofic. It also maps onto `G` with a free kernel |
| hyperlinear | we do not know | we do not know whether it survives in one of the two ways |
| solvable | not found | no room for the machine. Inside a variety of solvable groups the answer is yes: Kukin 1980, Kourovka Notebook 5.46 |
| no free subgroups | not found | no room for the machine |

A neighbouring question is about the target only: does every such group embed in a group of type `F_3`? Open; the classical last
step, Higman's rope trick, never gives one for an infinite group with at least one relation (Fournier-Facio and Zaremsky, [2607.21727v1](https://arxiv.org/abs/2607.21727v1), Question 1.3 and Theorem B).

## Three short proofs

**1. LEF does not survive.** A group is LEF if every finite piece of its multiplication table occurs in a finite group. A finitely
presented LEF group is residually finite (Vershik and Gordon), because one finite piece contains all relations. Let `G = Alt_fin(Z) ⋊ Z` be the
group of permutations of **Z** that is generated by the shift and one 3-cycle. Its word problem is solvable, and it is LEF: put the finite pieces on a long circle. But it contains the infinite simple group `Alt_fin(Z)`,
so it is not residually finite and lies in no residually finite group. The same `G` does lie in a finitely presented elementary amenable group,
Houghton's group `H_3`. So the obstacle belongs to the property and not to the group.

**2. The simple row is the Boone-Higman conjecture.** The conjecture says that a finitely generated group with solvable word problem embeds in
a finitely presented simple group. A recursively presented simple group has solvable word problem (Kuznetsov), so the conjecture gives the
row. Conversely, a finitely generated group with solvable word problem embeds in a finitely generated, recursively presented simple group
(Thompson 1980), and the row does the rest.

**3. Two rows contain famous problems.** Grigorchuk's group is infinite, recursively presented, every element has finite order, and its
growth lies between polynomial and exponential. A finitely presented group around it with the same property would be an infinite finitely presented torsion group,
or a finitely presented group of intermediate growth. The first exists by a [theorem of OpenAI](../../research/there-is-a-finitely-presented-infinite-torsion-group.md) (September 2026). That does not decide the row, which asks for such a group around every given one. The second is not known to exist.

## The two rows we find most beautiful

**Amenable: can one build a computer without free groups?** All known proofs of Higman's theorem write the program with free
groups. There is no simple reason for a no: finitely presented solvable groups can already have an unsolvable word problem (Kharlampovich),
so amenable groups can compute. And Grigorchuk's group does embed in a finitely presented amenable group (Grigorchuk 1998). What is missing
is a general machine. It cannot be one group for all: an amenable group whose relations can be listed never contains all other amenable groups of this kind
([theorem](../../research/no-universal-amenable-group-has-listable-rules.md)).

*First test.* Take a minimal subshift whose language is decidable. The commutator subgroup of its topological full group is infinite, simple, finitely generated
and amenable (Matui; Juschenko and Monod). Does it lie in a finitely presented amenable group? For the Fibonacci subshift yes: its full group exchanges intervals with
golden-ratio data, and so it lies in OpenAI's [polygon exchange groups](../../research/fp-simple-amenable-polygon-exchange-groups.md). In general we do not know.

**Effectively residually finite: is computability again the only obstacle?** A group is effectively residually finite if a program finds, for
every element that is not trivial, a finite quotient in which it survives. Every finitely generated subgroup of a
finitely presented residually finite group is like this ([Rauzy](https://arxiv.org/abs/2002.02540v2), Facts 3 and 4). Is the converse true for recursively presented groups?
Rauzy asks this at the end of Section 2 of the same paper, and also whether a stronger condition is necessary: that a program decides which finite quotients the group has. It is not: `F_2 x F_2` has a finitely generated subgroup for which no such program exists ([theorem](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients.md)). For metabelian groups it is true by the theorem of Baumslag and Remeslennikov, and for linear groups by [this page](../../research/linear-groups-embed-in-fp-linear-groups.md). A yes would be Higman's theorem for the residually finite world: the subgroups are exactly those that a computer can handle.

*First test.* Take two copies of the lamplighter group and identify the lamps at the places in a set `A` of integers. By Rauzy (Proposition 5) the result is
effectively residually finite for `A = {0} ∪ {1!, 2!, 3!, ...}`. Does it lie in a finitely presented residually finite group? For `A = {0}` it does: put each lamplighter
group into a finitely presented metabelian group and glue these two along one lamp. On the other side,
[it is enough](../../research/efrf-groups-frattini-embed-in-efrf-branch-groups.md) to treat branch groups.

## Limits

All searches were made on 16 December 2026, on the web, on arXiv and in this repository, and mostly show excerpts. "Not found" means only this. The two theorems and the three proofs were written by AI
agents, and each was read by another one, who also found the linear row and the Fibonacci example; no human expert has read them.
