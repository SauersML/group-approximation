---
rg: 2
id: nonamenable-groups-need-one-extra-element-per-copy
kind: claim
title: A group with at least five elements is nonamenable exactly when copies of any finite set fill it, if each copy may take at most one extra element from a fixed finite list of places
distinct_from:
  completing-finite-sets-counts-direct-factors: that is about one single shape for all copies, where the number of added elements depends on the group and can be infinite; here the copies may take different extra elements, and one is enough in every nonamenable group.
  every-group-is-monotileable: that asks for one single shape in every group; this allows finitely many shapes and characterizes nonamenable groups.
---
**In plain words.** Take a finite set F in a group and lay out copies of it without overlaps, as many as possible. Some elements of the group stay uncovered. Can each copy take care of at most one of them, close to it, such that everything is covered? In the plane ℤ² this fails for some F: the copies are too few. This page shows that the answer separates two worlds. In every nonamenable group, for instance in a free group, it works for every F. In every amenable group with at least five elements it fails for some F. A group is amenable if one can take averages over it.

**Definitions.** For a finite nonempty subset F of a group G and k ≥ 0 we say that F *fills G with k extra elements* if there are a finite set Z ⊂ G, a set C ⊂ G and for every c in C a set F_c with F ⊂ F_c ⊂ F ∪ Z and |F_c| ≤ |F| + k, such that G is the disjoint union of the sets cF_c, c ∈ C. So only finitely many shapes F_c occur.

**Statement.** Let G be a group.

1. If G is not amenable, every finite nonempty F ⊂ G fills G with one extra element.
2. If G is amenable and has at least five elements, there is a finite nonempty F ⊂ G that does not fill G with one extra element. If such a group G has an element of infinite order, then F = {1, a, a⁴, a⁶} is such a set for every a in G of infinite order.
3. *(One or no number.)* Let G be amenable, and suppose that G has an element of infinite order or finite subgroups of arbitrarily large order. Then for every k there is a finite nonempty F ⊂ G that does not fill G with k extra elements.

So for groups with at least five elements: G is nonamenable exactly when every finite nonempty F fills G with one extra element. The number five is best possible: in groups with at most four elements every nonempty F fills G with one extra element.

**The finite set Z is the point.** If the extra element may be arbitrarily far away from its copy, every infinite group has the property.

**One shape is different.** If all sets F_c must be equal, this one set is a tile of G. Then one extra element is not enough in all nonamenable groups: in F_2 × F_2 one needs two, and in F_2 × ℤ no fixed number is enough (`tile-cost-counts-the-factors`, `completing-finite-sets-counts-direct-factors`). Whether some finite number of extra elements, depending on F, is always enough is the open question `every-group-is-monotileable`.

**Idea.** *Nonamenable groups.* Around every finite set A of uncovered elements there is much more room than A itself has: the set of elements at distance at most r from A has at least q|A| elements, where q is as large as we like. So there are more than |A| copies near A. Hall's marriage theorem then gives every uncovered element its own copy.

*Amenable groups.* The set F = {1, a, a⁴, a⁶} has four elements, but its differences are 1, 2, 3, 4, 5, 6 and their negatives. So two copies start at least seven steps apart on every line g⟨a⟩, and on average each copy would have to cover seven elements. With one extra element it covers five.

**Remark.** The same count shows: a countable group is amenable exactly when every finite family of finite sets whose copies fill the group also does so with an invariant random choice.

**What was known.** The ingredients are standard. That nonamenability gives matchings with bounded displacement by Hall's theorem is well known; see the exposition of Ceccherini-Silberstein, Grigorchuk and de la Harpe, *Amenability and paradoxical decompositions for pseudogroups and for discrete metric spaces* ([arXiv 1603.04212](https://arxiv.org/abs/1603.04212)), and Whyte's theorem that a finitely generated group is nonamenable exactly when a nonabelian free group acts on it like by translations. Seward ([arXiv 1104.1231](https://arxiv.org/abs/1104.1231), Theorem 1.12) shows that every countable group is a disjoint union of copies of finitely many shapes of the same size, one of which contains a given F. There the other shapes need not contain a copy of F, and the theorem holds in amenable groups too. For amenable groups see also Downarowicz, Huczek and Zhang, *Tilings of amenable groups* ([arXiv 1502.02413](https://arxiv.org/abs/1502.02413)). We found no earlier statement of the characterization above (our graph, two web searches, and the introduction and Section 6 of Seward's paper, 2026-12-16; a short search only). As the proof is short, it may be known to experts.

**Open.** Does part 3 hold for all infinite amenable groups? The groups that are left are infinite amenable torsion groups in which the orders of finite subgroups are bounded. We know no such group.
