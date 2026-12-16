---
rg: 2
id: almost-symmetries-of-any-fg-sofic-group-are-sofic
kind: claim
title: "A finitely generated group is sofic if and only if the group of all its permutations that commute with right translations up to finitely many exceptions is sofic"
distinct_from:
  almost-symmetries-of-a-sofic-group-are-sofic: "That treats torsion-free groups and free products, also with free monoids as factors (which gives Thompson's groups). This treats every finitely generated group, also those that split over finite subgroups and those that split again and again without end."
  thompson-v-is-sofic: "That is about one group, given a preprint. This starts from any finitely generated sofic group."
---

**Setting.** Let `G` be a finitely generated group and `D` a finite set, not empty. `G` acts on `P = D x G` from the right by `(d,x)s = (d,xs)`. An *almost symmetry* of `P` is a bijection `g : P -> P` such that for each `s in G`

    g(ps) = g(p)s   for all but finitely many p in P.

It is enough to ask this for the elements `s` of a finite generating set. The almost symmetries form a group `Alm(D x G)`. For `D` a point we write `Alm(G)`.

**Theorem.** `Alm(D x G)` is sofic if and only if `G` is sofic.

**In words.** Draw a group as a network with one arrow for each element and each generator. An almost symmetry moves the points of the network and breaks only finitely many arrows. If finite networks can imitate the group, they can imitate all these rearrangements too. This holds for every finitely generated group, whatever the shape of its network: with one end, with two, or branching like a tree.

**How large are these groups?**

| `G` | `Alm(G)` |
|---|---|
| one end, for example `Z^d` with `d >= 2` | products of a left translation and a permutation that moves finitely many points, nothing else |
| the integers | the same translation near both ends; the group is an extension of the finitary permutations by the integers (Houghton's second group). For larger `D` the right ends can also be permuted among themselves, and the left ends too |
| infinitely many ends, for example a free group or a free product `H * Z` with `H` not trivial | branches can be cut off and put back elsewhere, in the style of Thompson's groups |

**The basis must be finite.** For an infinite set `D` every permutation of `D` gives an automorphism of `D x G`. So `Alm(D x G)` then contains every countable group, also those that are not sofic (such as the one of `left-orderable-group-that-is-not-hyperlinear`). The theorem is about networks in which finitely many starting points see everything.

**Why it is true.** One almost symmetry, or finitely many, can cut the network of `G` only along finitely many kinds of finite cuts. By a theorem of Dicks and Dunwoody these cuts are organised by a tree on which `G` acts with finite edge stabilizers. Inside a vertex group of this tree the given almost symmetries cannot cut anything: up to finitely many points they are translations there. So one takes fixed finite models of the vertex groups and connects them at random along the finite edge groups. A rearrangement near a point of such a finite network gives a network of the same kind. So the given almost symmetries permute the finite set of all these networks with a starting point, up to a small share.

**What is known.** The idea to let a group act on the set of all finite networks with a starting point (here: one for each element of `D`) is from Chaudkhari, Juschenko and Muliarchyk, *Thompson's groups are sofic*, https://arxiv.org/abs/2610.25415v1 (two arbitrary maps of a finite set; Remark 6.3 there treats quasi-automorphisms of the binary tree). Quasi-automorphism groups of trees: Bleak, Matucci and Neunhöffer, https://arxiv.org/abs/1312.1855v1 (the group `QAut(T_(2,c))` of the binary tree with two colours embeds into Thompson's group `V`); Nucinkis and St. John-Green, https://arxiv.org/abs/1412.7715v2. Permutations up to finite sets in general: Cornulier, *Near actions*, https://arxiv.org/abs/1901.05065v1; there (section 1.O, after Truss) `Alm(D x G)` would be called the almost automorphism group of the labelled graph of `D x G`, and Theorems 1.18 and 1.19 treat groups with one end. The tree: Dicks and Dunwoody, *Groups acting on graphs*, Theorem II.2.20, quoted as Theorem 2.1 in https://arxiv.org/abs/2310.15242v6. We found no statement on soficity of `Alm(G)` (web searches on 2026-12-16, topic words: quasi-automorphisms, near automorphisms, almost automorphisms, right translations, Houghton groups, ends of groups, sofic, excerpts only; and the word "sofic" does not occur in 1312.1855, 1412.7715 and 1901.05065). No claim of priority.

**Trust.** The theorem of Dicks and Dunwoody, Dunwoody's theorem on the structure tree (Theorem 2.14 in arXiv 2310.15242v6), and standard facts on groups that act on trees.

**Open.**

1. Groups that are not finitely generated.
2. Is `Alm(G)` hyperlinear if `G` is? The proof counts networks, and for matrices there is nothing to count.
3. Which of the groups `Alm(G)` are finitely generated or finitely presented? For free monoids this is studied under the name of quasi-automorphism groups.
