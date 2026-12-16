---
rg: 2
id: alike-networks-only-one-has-a-comb-tree
kind: claim
title: "Two sequences of finite cubic networks have the same local limit, the infinite cubic tree; in one of them each network has a spanning tree that is a comb, in the other no spanning tree is even nearly a comb"
distinct_from:
  almost-every-place-can-be-a-dead-end: "that is about distances in one infinite network; here two sequences of finite networks are compared through their spanning trees"
artifacts:
  - research/artifacts/comb-trees/comb.svg
---

**In plain words.** Two large networks can look the same from inside: choose a random place in either, look around as far as you like, and you see the same picture with the same probability. Must they then have the same kinds of spanning trees? A spanning tree is a choice of links that joins all places without a closed loop. In 2010 Miklós Abért printed this question. The answer is no. For networks with many links at each place this follows in a few lines from a lemma of Noga Alon, also from 2010. We give an example with three links at each place. In both our networks every place has three links, and around nearly every place there are no short loops. In the first network some spanning tree is a *comb*: one long path that passes through half of the places, and one tooth at each of them. In the second network no spanning tree is a comb, not even up to a small share of mistakes. A long path without teeth is different: up to a small share of mistakes, every network of this kind has a spanning tree that is a path.

![Left: two rings of 22 places, joined at random; an orange tree runs along the inner ring and has a tooth at each place. Middle: a random network in which every place has three links. Right: a branching tree without loops, which is what one sees around nearly every place in both](artifacts/comb-trees/comb.svg)

## Statement

All graphs are finite, connected and simple, with a common bound for the degrees, and the number of vertices goes to infinity. Convergence is local convergence (Benjamini and Schramm): for each `r` the ball of radius `r` around a uniformly random vertex converges in distribution. The *comb* `C` is the infinite tree that consists of a path, infinite in both directions, and one more vertex, the *tooth*, attached to each vertex of the path. Its root is a vertex of the path or a tooth, each with probability 1/2. `T_3` is the infinite tree in which every vertex has degree 3.

1. **No in general.** There are 3-regular graphs `G_n` and `H_n`, with the same number of vertices, which both converge to `T_3`, and spanning trees `T_n` of `G_n` that converge to `C`, such that for no choice of spanning trees `P_n` of `H_n` some subsequence of `(P_n)` converges to `C`. In fact, there is a constant `η > 0` such that with probability tending to 1 a random 3-regular graph with `N` vertices has this property: for each of its spanning trees, the ball of radius 2 in the tree is not a ball of radius 2 in `C` for at least `ηN` vertices.
2. **A path always exists.** Let `G_n` be 3-regular graphs that converge to `T_3`. Then they have spanning trees that converge to the infinite path.
3. **Yes if the limit is hyperfinite.** Let `G_n` and `H_n` converge to the same limit, and let this limit be hyperfinite. This means: for each `ε > 0` one can delete a share of at most `ε` of the vertices such that the remaining pieces have bounded size. It is so, for example, if the limit is a Cayley graph of an amenable group. If `T_n` are spanning trees of `G_n`, then `H_n` has spanning trees `P_n` such that for each `r` the distributions of the `r`-balls in the pairs `(G_n, T_n)` and `(H_n, P_n)` have distance tending to 0. So if the trees `T_n` converge, or the pairs `(G_n, T_n)`, then `P_n`, or the pairs `(H_n, P_n)`, converge to the same limit.

DERIVATION
alike-networks-only-one-has-a-comb-tree-proof

## The question

M. Abért, *Some questions*, 2 November 2010 (list on the author's web page), Question 36: "Let Gn and Hn be graph sequences that converge to the same limit. Let Tn be a spanning tree in Gn that is convergent. Does there exist a spanning tree Pn in Hn that converges to the same limit as Tn?"

The list says on its first page that some of the questions may already have been solved.

Item 1 answers the question with no. The question does not say whether the limit is that of the trees alone or that of the pairs (graph, tree). Item 1 gives "no" already for the trees alone.

**The answer "no" already follows from a printed lemma.** N. Alon (*On constant time approximation of parameters of bounded degree graphs*, 2010, Lemma 21) compares two sequences of `d`-regular graphs without short cycles. One is made of disjoint stars and a `(d-1)`-regular graph on their leaves, and `n/(d+1)` vertices dominate it. The other is random, and one needs `(1+o(1)) n ln d / d` vertices to dominate it, where `o(1)` goes to 0 for large `d`. Now replace the stars by one tree `T_n` whose inner vertices all have degree `d`, for example a caterpillar, and put a random `(d-1)`-regular graph on its leaves. This gives `d`-regular graphs `G_n` that converge to the `d`-regular tree, and `T_n` is a spanning tree of `G_n` with `(n-2)/(d-1)` inner vertices. Let `H_n` be random `d`-regular graphs. If they had spanning trees `P_n` with the same limit as `T_n`, then the share of inner vertices of `P_n` would tend to `1/(d-1)`. But each leaf of `P_n` has an inner vertex as its neighbour, so the inner vertices dominate `H_n`. For large `d` this is impossible. So this page is not the first source for the answer "no". What it adds is the case of degree 3, where it is not known whether counting leaves is enough (see below), an example that stays far from the comb at a constant share of the places, and items 2 and 3. Another AI agent of this project pointed out Alon's lemma after the page was written.

**For pairs there is a shorter answer**, found by the reader of our proof. Let `H_n` be random cubic graphs, and let `G_n` consist of two random cubic graphs of half the size, joined by exchanging one pair of edges. In `G_n` take a tree that is nearly a path in one half, and a typical random one in the other half. If `H_n` had trees with the same limit of pairs, then the places around which the tree looks like a path would be nearly one half of `H_n`, with few links to the other half. But random cubic graphs are expanders. For the trees alone this argument does not work, since one does not see the links outside the tree. That is what the comb is good for.

**Typical trees are different.** A *uniformly random* spanning tree has the same limit in both sequences. Its limit depends only on the limit of the graphs (D. Aldous and R. Lyons, *Processes on unimodular random networks*, arXiv:math/0603062, Proposition 7.1). So what one cannot see from inside is not what the typical spanning tree looks like, but which special ones exist.

## Why it works

At a vertex of degree 3 in the tree *all* links of the network are in the tree. So a comb tells us much more about the network than a tree usually does. It divides the places into two halves, the path and the teeth. Each place, with at most four exceptions near the ends of the path, has exactly two links to its own half and one link to the other. (A division in which each place has exactly one link to the other side is called a *perfect matching cut*.) Two rings that are joined one to one have such a division. In a random cubic network the expected number of such divisions is about `(2/3)^(N/2)`, up to a constant factor, where `N` is the number of places. So usually there is none.

## What was known

* Local convergence does not see everything. B. Bollobás and O. Riordan (*Sparse graphs: metrics and random models*, Random Structures and Algorithms 39, 2011) introduced a finer convergence for this reason. H. Hatami, L. Lovász and B. Szegedy (*Limits of locally-globally convergent graph sequences*, arXiv:1205.4356) studied it under the name local-global convergence, with examples such as random regular graphs and random bipartite regular graphs. Item 1 is one more example of this kind, seen through spanning trees. Item 3 is a short consequence of Corollary 10.6 of Hatami, Lovász and Szegedy. The theorem behind this corollary was proved independently by G. Elek (*Finite graphs and amenability*, arXiv:1204.0449).
* Item 2 follows quickly from a theorem of G. Elek and G. Lippner (*Borel oracles*, Proc. Amer. Math. Soc. 138, 2010): the size of a largest matching, divided by the number of vertices, converges if the graphs converge locally.
* The number of leaves of spanning trees of random cubic graphs is well studied, since it measures connected dominating sets. S. Acquaviva and D. Bal (arXiv:2211.05726) find spanning trees with at least `0.4591 n` leaves. A comb has `n/2`. Whether random cubic graphs have spanning trees with `(1/2 - o(1)) n` leaves is a case of their Problem 3.1. We show only that such trees are not nearly combs.

## What it is not

The method is the first moment, which is standard. The answer "no" for large degrees follows from Alon's lemma, as said above. What we did not find in print is the case of degree 3 and the comb as an example. Apart from the path, the statement does not say which trees *can* be found in every sequence with the limit `T_3`.

## Open problems

1. Which random trees are limits of spanning trees in *every* sequence of graphs that converges to `T_3`? The infinite path is one, by item 2, and the comb is not. The limit of uniformly random spanning trees is one, too. (The reader's argument: Proposition 7.1 of Aldous and Lyons is about the mean over the random tree. But the limit is ergodic, hence an extreme point among the unimodular laws, so nearly every spanning tree of `G_n` has nearly this limit.) More generally, by Corollary 7.7 of Hatami, Lovász and Szegedy and the repair in section 6 of our proof, every random forest on `T_3` is one that is a factor of independent labels, has only infinite trees and mean degree 2. So the question is what else there is.
2. Is hyperfinite exactly the right condition in item 3? That is, does each limit that is not hyperfinite have two sequences with different limits of spanning trees? For pairs (graph, tree) the shorter argument above gives yes for many limits of expanders.

**Status (2026-12-16).** Written proof by an AI agent (op-lists-graphs). One AI reader checked it line by line. They found the proof complete, corrected a credit and several sentences around it, and added the shorter answer for pairs. No human expert and no proof assistant has checked it. Searched on 16 December 2026: this repository, and five web searches on limits of spanning trees, on local and local-global convergence, on spanning trees and on perfect matching cuts of random cubic graphs, and on matchings in convergent sequences. These searches missed Alon's lemma, from which the answer "no" follows. We found no earlier paper that names the question.
