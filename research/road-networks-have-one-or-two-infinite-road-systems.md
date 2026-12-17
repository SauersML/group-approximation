---
rg: 2
id: road-networks-have-one-or-two-infinite-road-systems
kind: claim
title: "A random road network in the plane that looks the same at every zoom level has one infinite system of major roads or exactly two, and two is possible: the roads are then two disjoint trees (a question of David Aldous)"
---

**In plain words.** Zoom out on a road map: small roads disappear, bigger ones take their place, and the picture looks much the same. David Aldous turned this into an axiom and asked what such random networks can look like. One of the questions: take only the major roads, those that somebody uses far from home and far from the goal. Is there just one infinite connected system of them? The answer is: there is always one or two, never more, and two really happens. In that case the whole network consists of two trees that never touch on the way, only at the houses where trips begin and end. Each trip uses one of them. In our example two separate roads lead to infinity from every house. If from each house only one road leads to infinity, then there is only one system.

## The question

Asked by David Aldous in *Scale-invariant random spatial networks*, Electron. J. Probab. 19 (2014), no. 15, https://arxiv.org/abs/1204.0817, Open Problem 7 (number 33 in the arXiv version of 2012); see also the page [Scale-invariant random spatial networks](https://www.stat.berkeley.edu/~aldous/Research/OP/sirsn.html) in the list of open problems (rated 2.9 there; read on 2026-12-16).

A *SIRSN* gives for any two points `z,z'` of the plane a random route `R(z,z')`, a path of finite length, such that

* the laws of finitely many routes are invariant under translations, rotations and scalings;
* two routes that meet in two points agree between them;
* the length `D_1` of the route between two points at distance 1 has finite mean;
* `p(1) < ∞`. Here `p(r)` is the mean length per unit area of `E(∞,r)`, the set of all points on routes `R(ξ,ξ')` that are at distance more than `r` from `ξ` and `ξ'`, where `ξ,ξ'` run through dense random points (all points of Poisson processes of growing intensity).

Aldous calls `E(∞,1)` the major roads. It always has an unbounded connected component, and Aldous asks whether almost surely it has only one.

## Theorem

1. In every SIRSN, almost surely, `E(∞,1)` has exactly one or exactly two unbounded connected components.
2. If the SIRSN has the *unique singly infinite geodesics property* (almost surely only one infinite geodesic starts at a given point), then there is exactly one.
3. Up to an event of probability zero there are exactly two components if and only if there are no circuits, that is, no `E(∞,r)` with `r > 0` contains a compact connected set that separates a disc from infinity. In this case the union of all routes, taken without their end points, is a disjoint union of two trees, there is one unbounded component in each, and each disc contains starting points of routes in both.
4. There is a SIRSN with exactly two. It has bounded stretch (`D_1 ≤ 168`) and `p(1) ≤ 2 + 2√2`. In it exactly two infinite geodesics start at almost every point.

**The example.** Take a dyadic grid in random position: squares of side `2^n` for all integers `n`, each cut into four of the next size. Draw all sides and both diagonals of all squares. Where a side meets a diagonal, only one of the two stays connected: the diagonals at the centre of a square, the sides at the midpoint of a side. Then the sides form one tree, the diagonals form another, and the two do not meet. Any two points are joined in both trees, and in at least one of them at bounded stretch. Use the shorter way. Finally rotate and scale at random. Two routes in the same tree cannot violate the second axiom, and two routes in different trees do not meet.

This also shows that the unique singly infinite geodesics property does not hold in every SIRSN. Aldous had called it conceivable that it always does. For networks that have this property Aldous bounds the mean number of different trees of infinite geodesics near a point by `4p(1)` (Section 7.2), and calls the picture of several such trees, each with a dense set of leaves, "hard to visualize". The two trees here look like that, except that every point has a way to infinity in both.

## How the proof goes

* *Circuits.* Put `n` points on a circle. Since `D_1` has finite mean, all `n` routes between neighbours are short with probability near 1, and they form a loop. If two routes from the same point always start together, the loop can be cut free of the `n` points and becomes a circuit of major roads at a larger scale. So there are circuits around the origin at arbitrarily large scales, and an unbounded component has to meet all of them.
* *No circuits.* Then the roads are a forest. A point cannot meet the same tree in two ways: this would close a loop whose size is a positive random number with a scale-invariant law, and there is no such law. By scaling, each disc meets every tree. Two points that both meet trees 1 and 2 give a closed curve in these trees; a third tree would lie on one side of it and miss the discs on the other side.

## What was known

* The binary hierarchy model has only one unbounded component: Y. Shmalo, *Major roads and span length in scale-invariant random spatial networks*, November 2026, https://doi.org/10.5281/zenodo.24238907 (stated there as proved by AI agents). Part 2 gives this again, because Aldous proved the uniqueness of infinite geodesics for this model.
* The pair of trees and its bounded stretch: H. Le, L. Milenković, S. Solomon, T. Zhang, *Covering the Euclidean plane by a pair of trees*, https://arxiv.org/abs/2508.11507 (2025), for finite sets of points, with a tight analysis of their construction, `√26`; a constant for two trees also in A. Bikeev, A. Kupavskii, M. Turevskii, https://arxiv.org/abs/2508.16875 (2025). We found the pair without knowing these papers; the priority is theirs.
* Networks from Poisson lines with speed limits are SIRSNs: W. S. Kendall, Ann. Probab. 45 (2017), https://arxiv.org/abs/1403.1156; J. Kahn, Ann. Probab. 44 (2016), https://arxiv.org/abs/1503.03976. Their geodesics: G. Blanc, N. Curien, J. Kahn, https://arxiv.org/abs/2407.07887. Wherever uniqueness of infinite geodesics is known, part 2 applies.

* A partial answer to the question: A. Kriebel, 6 October 2026, https://github.com/AlecKriebel/Math/pull/881. For each `r`, finitely many unbounded components of `E(∞,r)` together come within `2r` of every far point. The number of components is left open there.
* The network on Poisson points is not a tree (Question 10 of the list): this follows from D. Aldous, *Route lengths in invariant spatial tree networks*, Electron. Commun. Probab. 26 (2021), no. 31, https://doi.org/10.1214/21-ECP401, Theorem 1.2, as A. Kriebel (https://github.com/AlecKriebel/Math/pull/882) and A. Ferudun (https://doi.org/10.5281/zenodo.23427972, full text at https://eulersolve.org/papers) showed in October 2026.

Other questions of Aldous's list are treated on `six-answers-on-scale-invariant-road-networks`.

## Attempts and limits

* The converse of part 2 is not claimed. A network with circuits might still have points with two infinite geodesics.
* First we tried to prove that infinite geodesics are always unique, by a planarity argument with three points and three trees. It excludes three geodesics but not two, and this led to the example.

**Status (2026-12-17).** Proved in `road-networks-have-one-or-two-infinite-road-systems-proof`. The proof was written by an AI agent. A second one, who had not seen it before, checked every step by hand and found it correct after small changes, which are made here. No human has refereed it. Searched: this repository, the titles of OpenAI's manuscripts, arXiv's list of papers with "scale-invariant random spatial" in the abstract (five papers), the list of papers at eulersolve.org (one paper on these networks, on question 10), six web searches, and GitHub. A separate search by another agent (17 December 2026) also found no earlier answer to the general question; arXiv's own search was not available then. Zenodo could not be opened that night; Shmalo's paper was read in the author's GitHub repository. Of Aldous's paper we read Sections 2 and 5 to 8 of a version on Aldous's site, not the journal's version. Of the paper on pairs of trees we read the introduction.
