---
rg: 2
id: infinite-routes-merge-in-scale-invariant-networks
kind: claim
title: "If from each point of a scale-invariant road network only one route leads to infinity, then all these routes merge, provided the routes depend measurably on their end points (question 6 (ii) of David Aldous)"
---

**In plain words.** In a random road network that looks the same at every zoom level, suppose that from each house there is only one way to infinity. Do the ways from two houses always join in the end? Colour each house by the "end of the world" that its way leads to. Zoom in on a house: almost all houses very near to it have the same colour, as for any reasonable colouring of the plane. But the picture looks the same at every zoom level. So almost all houses have this colour at every distance, and there is only one colour. The only assumption is that the colouring is reasonable: the route between two points must be a measurable function of the two points, and not be chosen by a separate coin for each point.

## The question

Asked by David Aldous in *Scale-invariant random spatial networks*, Electron. J. Probab. 19 (2014), no. 15, https://arxiv.org/abs/1204.0817, Open Problem 6 (ii) (number 32 (ii) in the arXiv version). The *unique singly infinite geodesics property* says: almost surely exactly one infinite path starts at 0 that is a limit of routes from 0 to points of a Poisson process. Property (49) says: the infinite paths from 0 and from `e = (1,0)` almost surely have a common tail. Does the first imply the second?

## Theorem

Let a SIRSN have the unique singly infinite geodesics property.

1. *If the routes can be chosen jointly measurable in the two end points and the randomness, then (49) holds.*
2. *If (49) holds, with or without this assumption, then almost surely there is one finite radius outside of which the infinite paths from all points of a dense Poisson sample in the unit disc coincide.*

The assumption in part 1 holds for networks of fastest routes, such as the binary hierarchy of Aldous and the networks of Poisson lines of Kendall and Kahn. It is not part of Aldous's axioms, which only speak about finitely many points at a time. For the binary hierarchy (49), and more, is a result of Aldous (Proposition 26 of the paper).

**Known before for single models.** For the networks of Poisson lines in the plane, with speed exponent `γ > 2`, the merging is a theorem of W. S. Kendall, [arXiv:1403.1156](https://arxiv.org/abs/1403.1156), Theorem 6.2: "With probability 1, for any point `x` there is one and only one `Π`-geodesic from `x` to `∞`; moreover all such infinite `Π`-geodesics eventually coalesce when sufficiently far away from the origin." The method is another one: with positive probability a bottleneck forces all geodesics through the same points, and by scale invariance this happens at infinitely many scales. The nearest relative of part 2 is Proposition 4.4 (ii) of E. Gwynne, J. Pfeffer and S. Sheffield, *Geodesics and metric ball boundaries in Liouville quantum gravity*, [arXiv:2010.07889](https://arxiv.org/abs/2010.07889): for each `r` there is an `R` such that the infinite geodesics from all points of the disc of radius `r` agree outside the disc of radius `R`.

**A sentence that sounds similar.** J. Kahn, *Improper Poisson line process as SIRSN in any dimension*, [arXiv:1503.03976](https://arxiv.org/abs/1503.03976) (Ann. Probab. 44, 2016), writes in Section 7: "being a SIRSN entails coalescence of geodesics, a very hyperbolic-like property." We read this as the merging of long routes in their middle part, which is what `p(1) < ∞` gives for every SIRSN. It is not a common tail of the infinite routes from two points: this can fail in a SIRSN, by `one-route-to-infinity-does-not-force-merging`, and the theorem above gives a condition under which it holds.

**Without the assumption of part 1** the answer to question 6 (ii) is no: in the network of `one-route-to-infinity-does-not-force-merging` each point tosses a coin, and with probability 1/2 the infinite routes of two points never meet.

**On question 6 (iii).** Aldous asks there whether (49) implies (50). Section 7.2 of the paper first asks whether (49) implies the conclusion of part 2, and then restates this conclusion as (50). Part 2 answers the question in its first form: yes. But (50) as printed says more. It speaks of all routes from a small disc to far points, not only of the infinite paths. In this form the answer is no: in the network of `merging-routes-do-not-force-a-common-exit` (49) holds and (50) fails, although the routes depend measurably on their end points.

## Attempts and limits

* *Without measurability.* We tried to build a network in which each point tosses a coin for one of two disjoint trees and changes the tree only at the scale of the distance to its goal. Our attempts with fastest routes broke: the short bridges between the trees, which keep the routes short, let every point change its tree. This is no proof that such a network does not exist. A network of this kind without fastest routes was found later: `one-route-to-infinity-does-not-force-merging`.
* *(50) as printed.* If it fails, then routes from points nearer and nearer to 0 to points farther and farther away follow a second path from 0 to infinity, although each single point uses it only up to a finite distance. Here we could neither build this nor exclude it. It was built later: `merging-routes-do-not-force-a-common-exit`.

**Status (2026-12-17).** Proof written by an AI agent in `infinite-routes-merge-in-scale-invariant-networks-proof`. A second AI agent read it line by line, compared the statements it cites with the arXiv text of the paper, and found it correct; one sentence was made exact and one explanation was added. No human expert has checked it. We found no earlier answer in one web search for this question and in the searches for `six-answers-on-scale-invariant-road-networks`. The public repository of A. Kriebel has texts on questions 5, 7, 8, 9 and 10 of the list; a search of its pull requests showed none on question 6. A separate search by another agent on 17 December 2026 (web, DataCite, GitHub) found no earlier answer for general networks, and it found the two results on single models named above. Later that day arXiv was searched by title and abstract too, with seven queries; it shows no earlier answer for general networks. A further search on the same day (zbMATH, Zenodo, GitHub, Aldous's talks) found none either. MathOverflow, MathSciNet and Google Scholar were not searched. The thesis of G. Blanc (*Poisson processes of roads and random geometry*, Paris-Saclay 2024, https://theses.hal.science/tel-04710891/) was read in parts: chapter 4, with N. Curien and J. Kahn, shows that geodesics near a point merge in the Poisson road metric, but nothing was found there on a common tail of infinite routes in the plane.
