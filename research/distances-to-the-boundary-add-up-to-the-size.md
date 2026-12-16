---
rg: 2
id: distances-to-the-boundary-add-up-to-the-size
kind: claim
title: "In every infinite vertex-transitive graph the distances from any vertex to the boundary points of a finite set add up to at least the size of the set, also if the graph is not unimodular; for groups this is a theorem of Zuk"
distinct_from:
  almost-every-place-can-be-a-dead-end: "that is about vertices from which no step leads further away; here the subject is an isoperimetric inequality for all finite sets"
  joining-places-at-distance-two-changes-betti: "that shows a number that is robust for unimodular graphs only; here an inequality known for unimodular graphs turns out to hold for all vertex-transitive graphs"
artifacts:
  - research/artifacts/boundary-distances/boundary.svg
  - research/artifacts/boundary-distances/boundary.py
---

**In plain words.** Take an infinite network in which all places look alike, and mark a finite set `A` of places. The boundary of `A` consists of the places outside that have a link into `A`. Stand at any place `b`, measure the distance to each boundary place, and add all these distances. The sum is at least the number of places in `A`. So a set can have a small boundary only if the boundary is, on average, far away from each place. For networks that come from groups this is a theorem of Andrzej Żuk from 2000. It was also known for all networks in which one can count fairly between places (*unimodular* ones). In 2010 Miklós Abért asked for a proof for all networks in which all places look alike. We give one.

![Left: a finite set with a place b and its boundary places. A shortest path crosses the set; the part inside is shorter than the way from its first boundary place to b and on to its last boundary place. Right: in a network without fair counting the path must be chosen so that its two ends weigh little: it goes up to heavy places and down again](artifacts/boundary-distances/boundary.svg)

## Statement

Let `G` be an infinite connected graph with finite degrees whose automorphism group is transitive on the vertices. For a finite set `A` of vertices let `∂A` be the set of the vertices at distance exactly 1 from `A`. Let `d` be the distance in `G`.

1. For each nonempty finite set `A` and each vertex `b` we have `Σ_(x in ∂A) d(b,x) ≥ |A|`.
2. If `b` is not in `∂A`, then even `Σ_(x in ∂A) (d(b,x) - 1/2) ≥ |A|`. This is sharp: on the infinite path there is equality for each interval `A` and each `b` in `A`.
3. (The tool.) Let `Γ` be the automorphism group of `G`, and let `w(v)` be the Haar measure of the stabilizer of `v`. For each `K` there is a finite geodesic (shortest path) from some `u` to some `v` such that the sum of `w` over its vertices is larger than `K (w(u) + w(v))`.

DERIVATION
distances-to-the-boundary-add-up-to-the-size-proof

## The question

M. Abért, *Some questions*, 2 November 2010 (list on the author's web page), Question 23: "Let G be an infinite vertex transitive graph, let A be a finite set of vertices of G and b a vertex. Show that `Σ_(x in ∂A) d(b,x) ≥ |A|`, where ∂A is the set of points of distance 1 from A. Known for unimodular vertex transitive graphs." So item 1 is the statement asked for.

## Why it works

Move one long geodesic around by all symmetries of the graph, evenly. Then each vertex is met equally often. If both ends of a moved geodesic lie outside of `A` and it meets `A`, then it enters `A` for the first time right after a boundary point `x` and leaves it for the last time right before a boundary point `y`. The number of its points in `A` is less than `d(x,y)`, and `d(x,y) ≤ d(b,x) + d(b,y)`. Adding this up over all moved geodesics gives the inequality, except for the geodesics that end inside of `A`. (Żuk's proof for groups also uses an invariant measure on geodesics.) If the group is unimodular, then a long geodesic has few ends for its length, and this error disappears. In general vertices have different weights, and the ends could carry most of the weight, for example if the geodesic always goes down in the middle. Item 3 says that this can be avoided. If each geodesic were light in the middle, then the graph would look like a hyperbolic space in which all light directions run together to one point. But then the group elements that fix a heavy vertex could not move a light vertex to many places, and they must.

## What was known

* **Item 1 for Cayley graphs is a theorem of A. Żuk**, *On an isoperimetric inequality for infinite finitely generated groups*, Topology 39 (2000), 947–956. An inequality of this kind had been conjectured by J.-C. Sikorav (so arXiv:2509.22731). We could not open the paper itself. We know it from its review and from papers that quote it, among them arXiv:0809.3286, Section 5.
* For unimodular graphs the printed list calls the inequality known, without a source. The argument above with long geodesics is a proof in this case, and it takes a few lines.
* L. Babai and M. Szegedy (*Local expansion of symmetrical graphs*, Combin. Probab. Comput. 1, 1992) bound `|∂A|/|A|` from below by `1/(diam(A) + 1)` for all vertex-transitive graphs, unimodular or not.
* T. Coulhon and L. Saloff-Coste bound the boundary by the growth of the group. R. Tessera and M. Tointon, *Sharp relations between volume growth, isoperimetry and escape probability in vertex-transitive graphs*, arXiv:2001.01467, Proposition 5.1, extended this to all vertex-transitive graphs; they call the case that is not unimodular new.
* A graph that is not unimodular is not amenable (P. Soardi and W. Woess, 1990). In fact `|∂A| ≥ 2|A|/(κ-1)` if all degrees are `κ`; the reader of this page gave a count of three lines, see Section 5 of the proof. So **in each fixed graph that is not unimodular, item 1 is in question only for sets of bounded size**. The point of item 1 is that it holds for all these graphs at once, with the constant 1. Item 3 has no such short cut that we know of.

## What it is not

* It is new only for graphs that are not unimodular.
* It gives no new growth or percolation results by itself.
* For item 3 the proof gives, in principle, a bound for the length of the geodesic by `K` and the degree, since (D) is used only for geodesics of bounded length. We did not compute it, and it would be enormous.

## Open problems

1. Let `b` be in `A`. Is `Σ_(x in ∂A) (d(b,x) - 1/2) ≥ |A| + κ/2 - 1`, where `κ` is the degree? For `A = {b}` there is equality. The reader computed the exact minimum of the left side minus `|A|` over all sets in a ball that contain `b`, for 12 graphs (among them the square lattice, the 3-regular tree and two Diestel–Leader graphs), and it was `κ/2 - 1` each time. If it is so in general, then equality in item 2 with `b` in `A` happens only on the infinite path, and item 2 holds also for `b` in `∂A`.
2. Is there a reasonable bound for the length of the geodesic in item 3, for given `K` and given degree?

**Status (2026-12-16).** Written proof by an AI agent (op-lists-graphs). One AI reader checked the proof line by line and found no gap, and tested item 2 by exact minimization in small balls of 12 graphs. The first version was "correct after changes", because of the credits; the reader read the changed version, too, and calls it "correct". After that only four wordings were changed, as the reader proposed. No human expert and no proof assistant has checked it. Searched on 16 December 2026: this repository, and web searches by the prover and the reader on isoperimetric inequalities in vertex-transitive graphs with sums of distances. We first missed Żuk's theorem for groups; the reader found it. We found no earlier proof for graphs that are not unimodular.
