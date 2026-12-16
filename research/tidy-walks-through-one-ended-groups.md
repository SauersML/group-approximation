---
rg: 2
id: tidy-walks-through-one-ended-groups
kind: claim
title: "A finitely presented group with one end has a walk through all its elements, with steps of length at most 3, that never comes back more than half way, up to a constant; for groups in general there is no such bound"
artifacts:
  - notes/new-branches/tidy-walk.svg
---

**In plain words.** You want to visit every element of an infinite group exactly once, always with short steps. When this is possible is known. Here we ask how *tidy* the walk can be. Must you leave something undone near home, go far away, and come back for it later? In a finitely presented group with one end you can always walk so that you never come back more than half way, up to a constant. In many groups you never come back by more than a constant: the walk is a spiral. But name any bound in advance, however generous: there is a group, even an amenable one with two generators, in which every such walk breaks it again and again.

**Words.** `G` is an infinite group with a finite generating set `S = S^-1`, and `|g|` is the word length. `B(r)` is the ball `|g| ≤ r`. We suppose that `G` has *one end*: for each `r` the graph without `B(r)` has exactly one infinite component `C_r`. The *filled ball* `U_r = G \ C_r` is `B(r)` together with the finite components, the *pockets*. It is finite. Let `p(r)` be the largest length of an element of `U_r`.

A *walk with steps at most `k`* is a list `g_1, g_2, ...` in which each element of `G` occurs exactly once, with `|g_i^-1 g_(i+1)| ≤ k`. How untidy it is, is measured by

    far(s) = the largest |g_n| such that g_n comes before some element of B(s), or lies in it.

So before the walk has finished `B(s)` it has been at distance `far(s)`, and not further. The *connection thickness* `th(n)` of Brieussel and Gournay is the least `r` for which the part of `C_(n-1)` with lengths from `n` to `n + r` is connected.

## Statement

1. *(Always at most double.)* Let `th(n) ≤ T` for all `n`. This holds if `G` is finitely presented, with `T` half the length of the longest relator, rounded down, in a finite presentation on the generators `S`. Then there is a walk with steps at most 3 and

       far(s) ≤ p(s + T) ≤ 2s + 2T      for all s ≥ 1.

   So after an element of length `n` the walk never visits one of length less than `n/2 - T`.
2. *(Pockets are the only obstacle.)* Every walk with steps at most `k` has `far(s) ≥ p(s - k)` for `s ≥ k`. So in item 1 the walk is as tidy as possible, up to constants in the argument.
3. *(Spirals.)* If `th` is bounded, a walk with bounded steps and `far(s) ≤ s + c` for some `c` exists if and only if the retreat depth of dead ends is bounded. So there are such spirals in `Z^d` for `d ≥ 2` with its standard generators, in all hyperbolic groups with one end, and in the Heisenberg group with its standard generators. There is none in the product of two lamplighter groups with the generators of both factors: by Brieussel and Gournay its `th` is at most 1 and its retreat depth is unbounded.
4. *(No bound in general.)* For every function `φ: N -> N` there is a group with two generators and one end, an extension of a locally finite group by `Z`, such that for each finite generating set and each walk with bounded steps `far(s) > φ(s)` for infinitely many `s`.
5. *(A question on spheres.)* For each finite generating set of the group in item 4, `th(n) > φ(n)` for infinitely many `n`.

DERIVATION
tidy-walks-through-one-ended-groups-proof

## What was known

* *Which infinite groups have such walks.* Seward (arXiv:1104.1231) proved that a finitely generated infinite group has a two-way walk with bounded steps if and only if it has one or two ends. Carrasco-Vargas (arXiv:2303.14820) proved that steps at most 3 are enough, for each generating set, and that the walk can be computed if the word problem is solvable. A one-way walk with bounded steps exists if and only if there is exactly one end; this is in arXiv:2611.09227, which we know from a search excerpt.
* *Steps at most 2.* A Cayley graph with one end has no cut vertex (a proof is in section 0 of the derivation). Thomassen (1978) proved that the square of a locally finite 2-connected graph with one end has a spanning two-way path. So for groups with one end steps at most 2 are enough for a two-way walk. We know Thomassen's theorem from later papers that quote it.
* *Spheres.* That `th` is bounded for finitely presented groups with one end is due to Babson and Benjamini, Timár, and Gournay; we cite J. Brieussel and A. Gournay, *Connectedness of spheres in Cayley graphs*, arXiv:1606.02506, Theorem 1.2. That `p(r) ≤ 2r` is due to Funar, Giannoudovardi and Otera. In the same paper Brieussel and Gournay show `th(n) = n + 2` for a lamplighter group and ask: "Are there one-ended groups with th(n) growing faster than n+2?" Item 5 gives such groups, in the sense "for infinitely many `n`"; with `φ(n) = n^2` the upper limit of `th(n)/n` is infinite. We do not know one with `th(n) > n + 2` for all large `n` and all generating sets. If `φ(n) -> ∞`, item 5 also answers the first half of their Question 9.2, "Is there a group which never has connected spheres?", since it holds for every finite generating set. We do not count this, or item 5, as a hard result: both follow quickly from Lemma 3.24 of Olshanskii, Osin and Sapir (below), that is, from the fact that the group agrees on very large balls with groups that have infinitely many ends. Their Question 9.1, thick spheres without deep dead ends, is answered in `no-dead-ends-and-still-thick-spheres`, by an explicit group that pal-scout found.
* The groups in items 4 and 5 are those of Olshanskii, Osin and Sapir, *Lacunary hyperbolic groups*, arXiv:math/0701365.

**Searched on 16 December 2026:** this repository, and five web searches: Hamiltonian paths in powers of infinite graphs, walks that finish balls in order, connection thickness and answers to the question above. We read parts of the sources of the three papers with arXiv numbers above and otherwise search excerpts. We found no earlier statement on the order in which such a walk can finish the balls.

**Who can use it.** Combinatorics: a second question for each theorem on Hamiltonian paths in infinite graphs, namely how orderly the path can be. Group theory: if `th` is bounded, the retreat depth of dead ends gets a meaning that needs no balls removed, namely how far one must come back. Computer science: to list all elements of a finitely presented group with one end by small changes, so that at each time a ball is complete, and nothing more than about twice as far has been touched.

## Open problems

1. *(Answered.)* Is there a finitely presented group with one end, and a generating set, for which no spiral exists? This is the question whether its retreat depth can be unbounded. Yes: [Diestel–Leader groups](finitely-presented-with-unbounded-retreat-depth.md). Open: the same for every finite generating set of one group.
2. Is the factor 2 needed? The product of two lamplighter groups is a first test, since item 1 applies to it. Brieussel and Gournay ask whether the ratio of retreat depth and length can come close to `1/2`.
3. Can steps at most 2 give the same tidiness?
4. The same questions for two-way walks.
