---
rg: 2
id: relators-with-every-beginning-shorter-than-half
kind: claim
title: "One can choose relators of length l such that each reduced word a little shorter than l/2 begins one of them and still no relation shorter than l appears; so each such path lies on a shortest cycle"
distinct_from:
  one-group-with-retreat-depth-near-half-the-length: "that uses this kind of choice again and again over hyperbolic groups to make deep dead ends; here is the choice itself, over a free group, with a sharper conclusion and a short proof"
  retreat-depth-can-be-half-the-length: "that is about lamplighter-like groups with exact retreat depth; here are hyperbolic groups with prescribed beginnings of relators"
---

**In plain words.** Take a tree in which every crossing looks the same, and glue it to itself along loops of length `ℓ`. We want that *every* path of length a little less than `ℓ/2` is the beginning of such a loop. That is a very large number of loops, and one would expect that together they produce much shorter loops. But if the second halves of the loops are chosen well, no loop shorter than `ℓ` appears at all. For paths longer than `ℓ/2` this is impossible in an infinite group: the whole graph becomes finite.

## Statement

Let `F` be the free group on `k ≥ 2` letters and `0 < δ < 1/2`. For all large `ℓ` there is a finite set `R` of cyclically reduced words of length `ℓ` such that

1. each reduced word of length at most `(1/2 - δ)ℓ` is the beginning of a word in `R`;
2. each reduced van Kampen diagram over `R` with at least one face has a boundary of length at least `ℓ`.

So `G = F/<<R>>` is an infinite hyperbolic group, torsion-free and not cyclic, of cohomological dimension 2. In its Cayley graph the shortest cycles have length exactly `ℓ`, and each path without backtracking with at most `(1/2 - δ)ℓ` edges lies on a cycle of length `ℓ`.

3. *For infinite groups the number 1/2 is the limit.* If `ℓ/2 < a ≤ ℓ` and each reduced word of length `a` is the beginning of a relator of length at most `ℓ`, then the group is finite.

DERIVATION
relators-with-every-beginning-shorter-than-half-proof

## Why this may be useful

* **All beginnings at once.** One often wants every element of a large sphere to have a partner, "the rest of its relator", at a known distance. Here this is possible with the best constant 1/2 and without any relation shorter than `ℓ`. In [one group](one-group-with-retreat-depth-near-half-the-length.md) it gives dead ends that are as deep as possible.
* **Compared with random relators.** For small `δ` there are so many relators that one is just below the density 1/2 of Gromov's random groups, where Ollivier's inequality `|∂D| ≥ (1 - 2d - ε)ℓ|D|` for the density `d` is very weak. A count suggests that two random relators share a piece of length about `2dℓ`, so that already for `d > 1/4` some relation is shorter than `ℓ`. The choice made here avoids this. The tool is the Lovász local lemma.
* **Compared with small cancellation.** For small `δ`, classical small cancellation does not reach this range. Each reduced word that is one letter shorter than the longest prescribed beginnings begins several relators, so there are pieces of length about `(1/2 - δ)ℓ`. This excludes `C'(1/6)` for `δ < 1/3`, and `C(4)` for `δ < 1/6`.
* **A counting trick.** Between the letters of the relators a diagram creates relations. The proof counts the classes of related letters. For relators that occur at least twice in the diagram this makes the usual difficulty with words that are related to themselves disappear.

**Over other groups.** Proposition 1 in the [long proof](one-group-with-retreat-depth-near-half-the-length-proof.md) is a version for each torsion-free hyperbolic group `H` that is not cyclic, for `δ < 1/10`: each element of length `floor((1/2 - δ)ℓ)` is the beginning of a relator of length at most `ℓ`, the quotient is hyperbolic and torsion-free, and nothing shorter than about `(1 - δ)ℓ` dies.

**Searched on 16 December 2026:** four web searches (excerpts only): random quotients with prescribed initial segments, small cancellation over hyperbolic groups and dead ends, Cayley graphs in which each path shorter than half of the girth lies on a shortest cycle, and random groups at density near 1/2. We did not find the statement. The local lemma has been used for choosing relators before, for example by Osajda (arXiv:1406.5015) for small cancellation labellings of graphs.

## Open problems

1. How close to `ℓ/2` can one go? The proof is written for a fixed `δ`. Its reader noticed that the estimates look uniform in `δ` and may give beginnings of length `ℓ/2 - C ℓ^(2/3) (log ℓ)^(1/3)`; we have not checked this in detail. Is `ℓ/2 - C log ℓ` possible?
2. Is there a direct construction, without the local lemma? For finite graphs, the incidence graphs of generalized polygons have the property that each path up to about half of the girth lies on a shortest cycle.
