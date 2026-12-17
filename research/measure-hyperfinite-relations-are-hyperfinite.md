---
rg: 2
id: measure-hyperfinite-relations-are-hyperfinite
kind: claim
root: true
title: "If a countable Borel equivalence relation is given by one transformation almost everywhere, for every probability measure, then it is given by one Borel transformation everywhere"
distinct_from:
  borel-amenable-iff-measure-hyperfinite: "That is a report that the hypothesis here is the same as Borel amenability. This asks for the conclusion at every point."
  borel-actions-finite-hirsch-length-hyperfinite: "That proves the conclusion for the actions of a class of groups. This asks for all relations at once."
---

**OPEN.** In the words of the field: is every measure-hyperfinite countable Borel equivalence relation hyperfinite?

**Who asked.** B. Weiss (1984) for Borel actions of countable amenable groups; A. Kechris (1993) and S. Jackson, A. Kechris and A. Louveau (2002) for amenable relations. By D. Ornstein and B. Weiss, and by A. Connes, J. Feldman and B. Weiss, it is true up to a set of measure 0, for each measure.

**What it would mean.** *Yes:* these two theorems hold at every point, and increasing unions of hyperfinite relations are hyperfinite. *No:* there is an obstruction to order that no measure can see. All proofs known to us that a relation is not hyperfinite use a measure.

**What does not count.** Special classes of groups; growth or dimension assumptions; "up to a null set" or "up to a meager set"; a reduction to another open question.

## Why it is hard

Amenability gives averages, and one needs choices. One goes from averages to choices with a random coin. For every point almost every coin is good, and for every measure almost every point is content with a given coin; but no coin is good for all points. The points cannot bring their own coins either: over an uncountable space there is no jointly Borel choice of independent fair coins, one for each point, since these would be uncountably many vectors in a separable Hilbert space with mutual distances `√2`.

## Attempts

All of this is by hand, of 16 December 2026, and has not been read by a second reader.

- **Rewrite it as an agreement.** *A reformulation, not progress on the answer.* For actions of amenable groups one can share countably many coins such that every point accepts almost every sequence of them. The relation is hyperfinite exactly if the points of each orbit can agree, by a Borel rule, on an accepted sequence up to finitely many places. The nearest notion in print is "Borel bounded" of C. Boykin and S. Jackson.
- **Look for a "no" with Turing cones in place of measures.** *Begun, no result.* Measure and category cannot give a "no", since amenable relations can agree on a large set for each of them. Under Martin's conjecture Turing equivalence is not Borel bounded (S. Thomas). One would need an amenable relation, given by computable maps, that is still so rich that every agreement is constant on a cone. The first thing that may fail: an amenable group moves information very little, so its orbits may be too poor for cones.
- **Build the agreement in stages, with priorities.** *Not begun.* The place to attack is where bad classes meet bad neighbours infinitely often.
