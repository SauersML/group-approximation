---
rg: 2
id: adding-bridges-makes-every-infinite-graph-fast
kind: claim
title: Bridges make an infinite network fast exactly if their ends are spread evenly, and one bridge at each place can make a transitive network as fast as the tree of its copies
distinct_from:
  rings-and-sheets-glued-at-random-converge-strongly: that is about finite rings and tori with random bijections, for all rules at once; this is about infinite graphs, with bridges that are chosen, and only about the simple random walk.
artifacts:
  - research/artifacts/bridges/bridges-on-a-line.svg
---

**In plain words.** A walker on an endless line comes back to the starting point again and again. On a branching tree the walker gets lost: the chance to be back after n steps is exponentially small. We call such networks *fast*. Now add bridges to a slow network, at most one at each place. Can this make it fast? Yes, always, and few bridges are enough, for example one end of a bridge in every thousand places. Only one thing matters: there must not be arbitrarily large regions without bridges. If there are such regions, then in a network that looks the same from every place no choice of bridges helps at all.

**Definitions.** Graphs are infinite and connected, and all degrees are finite. Let `P` be the simple random walk on a graph: go to a neighbor, each with the same probability. Its *spectral radius* is `ρ = limsup p_n(x, x)^{1/n}`, where `p_n(x, y)` is the probability to be in `y` after `n` steps from `x`. It does not depend on `x`. A graph of bounded degree is *fast* (nonamenable) if `ρ < 1`. By Kesten and Dodziuk this holds exactly if there is `c > 0` such that `|∂A| ≥ c|A|` for every finite set `A` of vertices, where `∂A` is the set of edges that leave `A`. A graph is *transitive* if for any two vertices some automorphism takes one to the other.

*Bridges* on `G` are additional edges between vertices of `G`; `G + B` is the graph `G` with the set `B` of bridges. (A bridge may be parallel to an edge of `G`. Then the walker chooses between both.) A set of bridges is a *matching* if no two of them have a common end, and a *perfect matching* if moreover each vertex is an end. A set `E` of vertices is *spread evenly* if there is a number `r` such that every ball of radius `r` in `G` contains a point of `E`.

## Statement

**1. (Few bridges are enough.)** Let `G` be an infinite connected graph of bounded degree, and let `E` be a set of vertices that is spread evenly. Then there is a matching `B` with all ends in `E` such that `G + B` is fast. The matching is constructed, not random: the statement is that good bridges exist, not that most choices are good.

**2. (Holes cannot be repaired.)** Let `G` be transitive, and let `E` be a set of vertices that is not spread evenly. Let `B` be any set of bridges with all ends in `E`, also many at one vertex, such that all degrees of `G + B` are finite. Then `ρ(G + B) ≥ ρ(G)`. In particular, if `G` is amenable, then `ρ(G + B) = 1`. (Here a place without a bridge has one neighbor fewer. The same holds if the walker *stays* at such a place with the chance that a bridge would have, compared with `G` where the walker stays at every place with this chance: inside a hole both walks are the same. This remark was added after the reading of the proof.)

**3. (As fast as possible.)** Let `G` be transitive. The *tree of copies* `Ĝ` consists of infinitely many copies of `G` and of bridges between them, one at each vertex, such that the copies are connected like the vertices of a tree. (If `G` is a Cayley graph of a group `Γ`, this is the Cayley graph of the free product `Γ * ℤ/2`.) Then `ρ(G + B) ≥ ρ(Ĝ)` for every perfect matching `B`, and there is a perfect matching `B` (again constructed, not random) with

`ρ(G + B) = ρ(Ĝ) < 1`.

**4. (The line.)** Let `G = ℤ`. Number the bridges as `{x_1, y_1}, {x_2, y_2}, …` such that every integer is an end of exactly one of them. If for each `k` the number `y_k` has distance at least `20k + 8` from `x_1, …, x_k, y_1, …, y_{k−1}`, then `ρ(ℤ + B) = 2√2/3`. This is the value for the tree in which every vertex has three neighbors, and no perfect matching gives less.

![Above: rooms with three doors each, joined like a tree. Below: each new bridge lands far away from all earlier ones](artifacts/bridges/bridges-on-a-line.svg)

## What this says

- **No infinite network is hopeless.** By part 1 every infinite connected graph of bounded degree can be made fast by a matching. Nothing else can be in the way. The bridges have to be chosen well: on the line the bridges `{2n, 2n + 1}` change nothing.
- **For amenable transitive graphs the condition is exact.** A set `E` of places can make `G` fast if and only if it is spread evenly. So "bridges with holes add nothing" is not special to one graph: it holds in all of them.
- **Chance leaves holes.** Let each place of an infinite amenable transitive graph get the permission to have a bridge by its own coin flip, with probability 99 percent. Then with probability one there are arbitrarily large balls without permission. So the network stays slow, in the sense that `ρ = 1`, whatever bridges are built between permitted places, as long as all degrees stay finite. One permission in every thousand places in regular distances is better than 99 percent by chance. (A remark without proof: this is about returning with exponentially small probability, starting anywhere. It does not exclude that a walker in such a network moves away with positive speed. In a finite ring with `N` places the largest hole has only about a constant times `log N` places.) The finite form of this is on ga-reduced's page `few-bridges-on-a-ring-best-in-groups-of-three-or-two`: on a ring with few bridges, random places lose at least a factor of order `log B` in the angle against well-chosen places, where `B` is the number of bridges. On an infinite transitive amenable graph they lose everything.
- **One line can do what a tree does.** By part 4 the line with one suitable bridge at each place has the same spectral radius as the 3-regular tree. It is a graph with a Hamiltonian line, and no infinite connected graph with all degrees 3 has a smaller spectral radius. In the same way, by part 3, a `d`-regular tree can become as fast as the `(d+1)`-regular tree.

**Idea for part 1.** Divide the network into rooms of bounded size with at least three doors each. Use the bridges to join the rooms like the vertices of a tree with three branches everywhere. Every finite set of rooms then has at least as many bridges to the outside as it has rooms.

**Idea for part 2.** Inside a large hole the walker does not notice the bridges.

**Idea for part 3.** Build the bridges one after another. Each starts at the first free place and lands far away from everything that was used before. A round trip that really uses bridges has a bridge with the largest number. At its landing point the walker must walk a long way without help. So such round trips are rare, and one can choose the distances so large that all of them together do not matter.

## What was known

That a graph is fast exactly if it has no finite sets with small boundary is due to Kesten for groups, and to Dodziuk and others for graphs. For regular graphs that are covered by a tree the spectral radius is determined by the growth of the number of closed paths without backtracking (Grigorchuk, Northshield); graphs with the same spectral radius as the tree are called infinite Ramanujan graphs, see R. Lyons and Y. Peres, "Cycle density in infinite Ramanujan graphs", [arXiv 1310.0489](https://arxiv.org/abs/1310.0489) (cited from a search result and from memory). By this criterion part 4 could also be proved by counting closed paths.

*Random bridges on finite graphs* are well studied. B. Bollobás and F. Chung (SIAM J. Discrete Math. 1, 1988) showed that a cycle with a random perfect matching has almost the smallest possible diameter. J. Hermon, A. Sly and P. Sousi, [arXiv 2008.08564](https://arxiv.org/abs/2008.08564), showed that a finite graph of bounded degree whose components have at least three vertices, together with a random perfect matching, has a sharp mixing time (cutoff) with high probability. The nearest to parts 1 and 2 is A. Flaxman, "Expansion and lack thereof in randomly perturbed graphs" (Internet Mathematics 4): a connected finite graph becomes an expander if each vertex gets one random edge, but not always if only a very sparse random graph is added. This is the finite side of "chance leaves holes". ga-reduced's page `rings-and-sheets-glued-at-random-converge-strongly` shows that a long cycle with a random matching behaves like the tree for all rules at once. On an infinite graph there is no uniformly random perfect matching, so these results do not carry over directly; here the bridges are constructed.

*Trees in fast graphs.* I. Benjamini and O. Schramm (Geom. Funct. Anal. 7, 1997) showed that every graph with positive Cheeger constant contains a tree with positive Cheeger constant. Part 1 goes the other way: it puts such a tree of rooms into a slow graph.

We found no earlier statement of parts 1 to 4 (this graph and five web searches, 2026-12-16; short searches, and the papers above were seen only in search results or are cited from memory). Parts 1 and 2 are simple and may be known to experts.

## Questions

1. *Mostly answered.* How fast can `ℤ + B` be if only every `r`-th place has a bridge? With bridges between these places only, the angle is at most `π/(6r)`, the value for the tree of copies when `r` is large. But with some more bridges, whose ends have density zero, it comes near `π/r`, and nothing is better: `bridges-on-infinite-networks-work-as-traps`. For finite rings see `few-bridges-on-a-ring-best-in-groups-of-three-or-two`. Open: is the value of the tree of copies reached exactly by bridges between these places only? We expect that the proof of part 3 carries over, but have not written this out.
2. *Answered.* Part 3 is about one rule, the simple random walk. No perfect matching is best for *all* rules at once, but some are as near to it as one likes: `no-set-of-bridges-is-best-for-all-rules`.
