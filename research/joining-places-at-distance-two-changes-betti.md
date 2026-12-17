---
rg: 2
id: joining-places-at-distance-two-changes-betti
kind: claim
title: "Joining all places at distance two can also raise the first L2 Betti number of a vertex-transitive graph, defined by the free spanning forest: for a tree of wheels it goes up from 7/10 to (4563171 + 4635 sqrt 3)/6439082"
distinct_from:
  alike-networks-only-one-has-a-comb-tree: "that is about single spanning trees in finite graphs with the same limit; here the graph is one infinite graph in which all places look alike, and the random spanning forest is the uniform one"
artifacts:
  - research/artifacts/tree-of-wheels/wheels.svg
  - research/artifacts/tree-of-wheels/wheels.py
  - research/artifacts/tree-of-wheels/finite.py
  - research/artifacts/tree-of-wheels/grandparent.py
---

**In plain words.** Take an infinite network in which all places look alike. Choose at random links that connect as much as possible without closing a circle (the *free uniform spanning forest*). Count how many chosen links a place has on average, halve this, and subtract one. For networks that come from groups this number is a famous one, the first `L²` Betti number of the group, and it does not depend on how the network was drawn from the group. In 2010 Miklós Abért asked whether it is still robust for all networks in which all places look alike: does it stay the same if one also links all places at distance two? The answer is no. Alec Kriebel gave it first, with the grandparent graph, where the number goes down (see "The question" below). On this page there is a network where it goes up. In the network of the picture each place is the hub of one wheel and lies on the rim of another. There the number is `7/10`. After linking all places at distance two it is `0.70991…`, an irrational number. The difference is small, but it is there. Neither network comes from a group. It is known that the number is safe wherever one can count fairly between places (*unimodular* networks). In our network one cannot: each hub has four rim places, but each rim place only one hub.

![A tree of wheels. Each place is the hub of one wheel with four spokes and lies on the rim of another wheel. On the right the places at distance one and two from one place are marked; after linking them the number goes from 0.7 to 0.70991](artifacts/tree-of-wheels/wheels.svg)

## Statement

Let `X` be an infinite connected graph with finite degrees whose automorphism group is transitive on the vertices. Let `F(X)` be its free uniform spanning forest: the limit of the uniform spanning trees of finite connected pieces that grow to `X`. Put

`β(X) = (expected degree of a vertex in F(X)) / 2 - 1`.

`X²` is the graph on the same vertices in which `x` and `y` are neighbours if their distance in `X` is 1 or 2.

*The graph `G`.* Every vertex has one *parent* and four *children*, without end in both directions, so that this gives the 5-regular tree. The four children of each vertex are also joined in a cycle of length 4. So `G` is a tree of wheels with four spokes; all degrees are 7, and all vertices look alike. This is the pyramid graph `Py_1` of G. Pete and Á. Timár, *The free uniform spanning forest is disconnected in some virtually free groups, depending on the generator set*, arXiv:2006.06387, Section 5. They study the number of trees in the forest, not the degree.

*The graph `P`.* Every vertex has one parent and two children, and is joined to its parent and to its grandparent. This is the *grandparent graph* of the 3-regular tree.

1. `β(G) = 7/10`, and `β(G²) = (4563171 + 4635 √3)/6439082 = 0.7099147138…`. So the number goes up.
2. (Known.) Let `X` and `Y` be two connected graphs with finite degrees on the same set `V` of vertices. Let `Γ` be a closed subgroup of the group of all permutations of `V` that is unimodular in its topology and acts on both graphs by automorphisms, transitively on `V`. Then `β(X) = β(Y)`. So `β(X²) = β(X)` if the automorphism group of `X` contains such a group. This is so for all Cayley graphs.
3. The unimodular group cannot be replaced by an arbitrary transitive group. The automorphism group of `G` is transitive on the vertices and acts on three graphs with the same vertices: the 5-regular tree, `G`, and the graph in which each vertex together with its four children is completely joined. Their numbers are `3/2`, `7/10` and `3/5`.
4. (Not the first answer of this kind, see "The question".) `β(P) = (10 - √2)/14 = 0.61327…`, and `β(P²) < 0.6024`. So the number can also go down.

DERIVATION
joining-places-at-distance-two-changes-betti-proof

## The question

M. Abért, *Some questions*, 2 November 2010 (list on the author's web page), Question 24: "One can define the first L2 Betti number of an arbitrary vertex transitive graph G, from the expected degree of a free spanning forest of G. Does G and G² have the same first L2 Betti number? When G is a Cayley graph for a group Γ, this number only depends on Γ, and not on the generating set, hence it is true there."

The list does not say which free spanning forest is meant. We take the uniform one, because for this one the statement on Cayley graphs in the question is a known theorem. For the minimal one it fails, at least if generators may be repeated (see below).

**Who answered it.** The question was first answered by Alec Kriebel (Zenodo [10.5281/zenodo.23575190](https://doi.org/10.5281/zenodo.23575190), 22 October 2026; [pull request 1407](https://github.com/AlecKriebel/Math/pull/1407), opened 21 October): for the grandparent graph the number goes down. We found item 4 separately and later, in December 2026. What this page adds, as far as the abstract shows, is a graph where the number goes up, with its exact value. We have read only the abstract of that work.

## Why it works

The random forest is given by a projection. It projects onto the space of all functions on the vertices, up to constants, whose differences along the edges have a finite sum of squares. `X` and `X²` have the same functions of this kind, only the measure of size is a different one. So `β(X)` and `β(X²)` are the "dimensions" of one space, measured in two ways. A dimension does not feel such a change if it comes from a trace. It comes from a trace if places can be counted against each other fairly, that is, in the unimodular case. In `G` this fails, and then this reason for equality is gone. The rest is an exact calculation. It is short since in `G²` all children of a vertex have the same neighbours outside of the branch below this vertex. So each branch acts on the rest like one single resistor between a vertex and the set of its children. Its strength `s` satisfies `s² = 8s + 176`, which gives `s = 4 + 8√3`.

## Other sizes

The same formula works for wheels with `d` spokes. (`d = 3` is the unimodular case, since then the wheel is a complete graph.)

| spokes `d` | `β(G)` | `β(G²)` | difference |
|---|---|---|---|
| 4 | 0.7000000 | 0.7099147 | 0.0099 |
| 5 | 0.9090909 | 0.9267741 | 0.0177 |
| 6 | 1.1250000 | 1.1478424 | 0.0228 |
| 8 | 1.5666667 | 1.5948792 | 0.0282 |
| 20 | 4.2485292 | 4.2838048 | 0.0353 |
| 1000 | 223.3831910 | 223.4237593 | 0.0406 |

The rows with `d ≥ 5` are numerical values of the formulas in Sections 2 and 3 of the proof, not exact statements. The formulas also give `β(G²) = β(G)` if the children are not joined at all or are all joined, as it must by item 2.

## What was known

* Item 2 is known. D. Gaboriau (*Invariant percolation and harmonic Dirichlet functions*, arXiv:math/0405458) defined the first `L²` Betti number of a unimodular transitive graph. H. D. Petersen (*L²-Betti numbers of locally compact groups*, arXiv:1104.3294, Theorem 5.22) showed that it is the one of the group, if each vertex stabilizer has measure 1. The formula "expected degree `= 2β + 2`" for unimodular graphs is stated by R. Lyons, Y. Peres and O. Schramm (*Minimal spanning forests*, arXiv:math/0412263, proof of Corollary 3.24); it rests on I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001). We give a short direct proof.
* P. Tang, *Weights of uniform spanning forests on nonunimodular transitive graphs*, arXiv:1908.09889, studies these forests on graphs like ours, among them the grandparent graph. Pete and Timár write that the effect of adding a few edges in a transitive way is unclear; they mean the number of trees. In both papers we found no expected degree for graphs that are not unimodular.
* If `β(X) = 0`, then `β(X²) = 0`, and conversely. For the *wired* forest has expected degree 2 on every infinite transitive graph. So the number is 0 exactly if the free and the wired forest agree, that is, if all harmonic functions with finite energy are constant. This does not change from `X` to `X²` (P. Soardi, *Rough isometries and Dirichlet finite harmonic functions on graphs*, Proc. Amer. Math. Soc. 119, 1993).

## What it is not

* It says nothing new about groups. For Cayley graphs the number does not change.
* For the free *minimal* spanning forest the expected degree can depend on the generators even for groups (A. Thom, *The expected degree of minimal spanning forests*, arXiv:1306.0303; there generators may be repeated). This is a different forest.
* It does not exclude that another number, with suitable weights, is robust for all vertex-transitive graphs.

## Open problems

1. Does `β(X^n)` converge for `n -> ∞`, for each vertex-transitive `X`? Here `X^n` joins all places at distance at most `n`. The limit must depend on more than the group: in item 3 the numbers of the first and the third graph never change, since these are Cayley graphs, of the free products of five groups of order 2 and of two groups of order 5. For `G^n` with `n = 1, ..., 5` one reader found the numerical values 0.7000, 0.7099, 0.7144, 0.7167, 0.7181.
2. For which vertex-transitive graphs does the number go up, and for which does it go down?
3. Does `β(X²) = β(X)` ever hold for a graph with `β(X) > 0` whose automorphism group is not unimodular?

**Status (2026-12-16).** Written proof by an AI agent. Two AI readers checked items 1 to 3 line by line and recomputed the numbers with their own methods; both called the first version "correct after changes". One of them found item 4. The prover wrote its proof and its program, and this reader checked them; so nobody without a part in it has checked item 4. The published report is by this reader and calls the present version "correct". No human expert and no proof assistant has checked it. The numbers in item 1 were computed in two ways: by the formula, in exact arithmetic, and for finite pieces with 8 and 16 levels by eliminating vertices one after the other (0.7099147139 with 16 levels). Item 4 was found by one of the readers, as an answer to a question in the first version of this page; the prover then checked it by hand and with a program of its own. Searched on 16 December 2026: this repository, and web searches by the prover and both readers on the first `L²` Betti number and spanning forests of vertex-transitive graphs that are not unimodular. These searches missed the earlier answer by Alec Kriebel, which was found on 17 December 2026 and is named under "The question".
