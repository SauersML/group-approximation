# gem-lantern-3: Errors do not add up on a tree
1. On a road every pothole stops you; in a tree with many branches a few broken twigs never stop you from climbing for ever.
2. Picture: a binary tree, one node in a thousand is broken; from almost every place there is still an infinite climb over whole nodes.
3. Group: lamps K_w for every node w of the binary tree, K a finite group with K_w sitting in K_w0 x K_w1 as pairs (k, k); two moves x_0, x_1 with
   x_i K_w x_i^-1 = K_iw; on top a group that shuffles the nodes so that no invariant average on the ends of the tree exists.
   Finite thing: d x d matrices. An exact representation sees a finite non-empty set Y of ends, at most log d of them. Give each end of Y the same
   weight: an invariant average on the ends. Contradiction.
4. That is the whole exact proof: finite dimension -> finite set of rooms -> fair average over the rooms -> the paradox forbids it.
5. Errors: x_0, x_1 are free, so x_0^, x_1^ act exactly, and the relation at node w is the SAME relation carried by w^. So its error is the same small
   e at every depth: errors do not grow with depth. For permutations: choose a card at random; the broken nodes seen from it form a percolation on
   the tree with density e that is invariant, and on a tree an invariant percolation with density near 1 has infinite clusters (mass transport,
   five lines, no spectral gap). So a typical card sees an infinite tree of exact relations although the imitation was only good to a finite depth.
6. The mirror test (my own wall): the group acting on its own Bernoulli space passes every test made of local rules and averages. So a proof has to use
   finiteness in a place where that space differs: a count, an integer, a dimension. Here: the number |Y| <= log d.
7. Missing: independence. Infinitely many whole nodes under ONE card do not yet make infinitely many independent lamps; the other cards reached by
   the lamps can be broken. Exact statement wanted: from an infinite cluster of whole nodes deduce |Y| > log d, or find a bounded quantity
   that doubles.
8. Length: 2 pages for shuffles if 7 is solved; matrices need a percolation for projections, which I do not have.

CORRECTION by the author, the same night. Item 5 says too much. True and proved (five lines, exact): with two free letters all but 3 e of the cards lie in
an INFINITE good cluster. False: that this cluster goes deep. Example: cards = W x Z/H, both letters go one floor up, the ground floor is broken, e = 1/H.
Every good cluster stays between two broken floors, depth less than 1/e, no better than adding up errors on a road; and nobody climbs for ever.
So the title is only half true and the card does not work as it stands. Lemma, example and what would revive it:
research/gem-few-bad-points-leave-infinite-clusters.md on main.
