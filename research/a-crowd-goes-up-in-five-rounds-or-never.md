---
rg: 2
id: a-crowd-goes-up-in-five-rounds-or-never
kind: claim
title: "An infinite crowd stands on G x Z, one person at each place, and in each round people may only change places with a neighbour: everybody can go up one floor in five rounds, for a suitable finite generating set, if G is not amenable, and in no finite number of rounds if G is amenable"
distinct_from:
  copying-price-n-to-the-1-over-d: "That counts letters of one group of bounded moves on a lattice pattern. This allows all changes of places between neighbours and counts rounds."
---

**The question.** One person stands at each element of an infinite group. In a *round*, some disjoint pairs of neighbours change places, as many pairs as we like, and all others stay. Which moves of the whole crowd can be made in finitely many rounds? The first test: the group is `G x Z`, a house with floors `n` in `Z` over the ground `G`, and everybody wants to go up exactly one floor.

![Can a whole crowd go up one floor?](../notes/crowd/crowd.svg)

**Definitions.** Let `G` be a group with a finite symmetric generating set `S` that does not contain 1. The neighbours of `(g,n)` are `(g,n+1)`, `(g,n-1)` and `(gs,n)` for `s` in `S`. A round is a permutation `rho` of `G x Z` with `rho^2 = 1` that sends each place to itself or to a neighbour. Let `r_S(G)` be the least number of rounds whose product is the map `(g,n) -> (g,n+1)`, and infinity if there is none. Let `h` be the edge expansion of the Cayley graph: the infimum of `|dF|/|F|` over all nonempty finite sets `F` in `G`, where `dF` is the set of edges that leave `F`. The group is amenable if and only if `h = 0`.

**Theorem.**

1. *Never.* If `G` is amenable, then `r_S(G)` is infinite for every `S`.
2. *Five rounds.* If `G` is not amenable, then `r_S(G) = 5` for a suitable `S`. For the free group on two letters this holds for the standard letters. For no group and no `S` are fewer than 5 rounds enough.
3. *The count measures how far `G` is from amenable.* For every `S`

        max( 5, sqrt(2/h) )  <=  r_S(G)  <=  (|S|+1)(1/h + 3),

   where `1/h` is infinite for `h = 0`.

4. *Quantum circuits do not help over amenable groups.* Put a system with `q >= 2` levels at each place, and allow in each round any unitary gates on disjoint pairs of neighbours. The shift of all systems by one floor is such a circuit with finitely many rounds if and only if `G` is not amenable.

**The idea.** *Never:* if two people on neighbouring floors change places, one goes up and one goes down. So through every floor the balance stays zero, and if everybody is to go up, help must come from the side. Over a large flat region the help has to come through the edge, and there is hardly any edge.
*If not amenable:* then there is a flow on the ground in which at every place more comes in than goes out. Two neighbouring columns can trade: in one all people go up by `k` floors and in the other all go down by `k`, in `k + 2` rounds. Every second person moves over to the neighbours, then in both columns half of the people go up while the other half goes down, then the guests go home. Adding these trades along the flow, everybody goes up by one.
*Five rounds:* over a tree in which each place has one parent and two children there is a pattern with seven kinds of floors, in which everybody moves in every round, and each round is the one before, shifted by three floors.

![The five rounds](../notes/crowd/five-rounds.svg)

**Play it by hand.** Over a tree in which every place has one parent and two children, called child 0 and child 1, write a mark from 0 to 6 on every floor of every column, going up in the order 0, 1, ..., 6, 0, 1, ... On one and the same floor the column over the child 0 has the next higher mark, and the column over the child 1 the next lower one. In each round every person looks at the mark where they stand:

| Round | go to the parent | go to the child 0 | go to the child 1 | change with each other: the first goes up, the second down |
|---|---|---|---|---|
| 1 | 0 | 6 | 1 | 2 and 3, 4 and 5 |
| 2 | 3 | 2 | 4 | 5 and 6, 0 and 1 |
| 3 | 6 | 5 | 0 | 1 and 2, 3 and 4 |
| 4 | 2 | 1 | 3 | 4 and 5, 6 and 0 |
| 5 | 5 | 4 | 6 | 0 and 1, 2 and 3 |

Every move is a change of places: the person who goes to the parent changes with a person who goes to a child. The seven kinds of floors, named by the mark on which a person starts, then have these stories:

| Start | Round 1 | Round 2 | Round 3 | Round 4 | Round 5 |
|---|---|---|---|---|---|
| 0 | to the parent | down | home | up | up |
| 1 | to the child 1 | up | up | home | down |
| 2 | up | to the parent | down | home | up |
| 3 | down | to the child 0 | up | up | home |
| 4 | up | up | to the parent | down | home |
| 5 | down | to the child 1 | up | up | home |
| 6 | to the child 0 | up | up | home | down |

Everybody goes up twice, down once, and out and home again: one floor up in five rounds.

**What it says.** Amenable groups are often described by averages, by random walks or by paradoxical decompositions. Here is a description that one can play: *a group is amenable if and only if a crowd over it cannot rise by changing places.* It is a finite and local form of a paradox: nobody is created, all people come home to their column, and each person meets only neighbours.

**Who can use this.**
- *Reversible computing and quantum cellular automata.* On a line the shift is the basic example of a local reversible map that is not a circuit of finite depth (index of Gross, Nesme, Vogts and Werner). Part 4 says over which grounds this obstruction disappears. Over a 3-regular tree the shift is a circuit of depth 5 of swaps.
- *Networks.* `r_S(G)` is a cost of moving everything in one direction with full occupancy and no free places, and the expansion of the network controls it from both sides.
- *Geometry of groups.* `r_S(G)` is a new number for a group with generators. For fixed `|S|` it lies between two powers of `1/h`.

**The general rule.** Every move of the crowd on a group `H` by a bounded distance has a flow: join each place to its image by a short path; the sum of the paths is a bounded cycle, and its class in the uniformly finite homology `H_1^uf(H;Z)` of Block and Weinberger does not depend on the paths. The flow of a composition is the sum of the flows. When two people change places, the two paths cancel, so a product of rounds has flow 0. If a bounded number of extra people per place may take part, one expects the converse: this is close to a lemma of Freedman and Hastings for compact spaces, with a sketched proof (arXiv:1902.10285, Lemma 2.11), and to a theorem of Li on the abelianization of stabilized full groups of ample groupoids (arXiv:2209.08087, Theorem 6.12), and we do not claim it. Our theorem is about exactly one person per place, and about the number of rounds.

**Open.**
- What is the right power of `1/h` in part 3, between `1/2` and 1?
- Is flow 0 enough for a move of a crowd with one person per place, on every infinite finitely generated group?
- For which Cayley graphs are 5 rounds enough?
- Can quantum circuits do it in fewer rounds than changes of places?

**Answered since.** How fast can a crowd rise in the long run? At the full speed of one floor per round, over every group that is not amenable: `a-crowd-rises-at-full-speed-or-never`.

**Literature** (2026-12-16; three web searches, and four papers read in full or in part). Ludewig (arXiv:2603.10501) shows that quantum cellular automata modulo circuits form a coarse homology theory. There the systems at a place may be arbitrarily large, and extra systems may be added without a bound; amenability, and the number of rounds that a shift needs, do not appear. That a bounded flow with excess 1 at every place exists exactly over non-amenable groups is due to Block and Weinberger, and that a shift next to its inverse is a circuit is standard for cellular automata; the upper bound in part 3 puts the two together. Juschenko and de la Salle (arXiv:1301.4736) study all permutations with bounded displacement, without circuits. We found no earlier description of amenability by changing places, and no earlier count of rounds.
