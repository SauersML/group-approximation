---
rg: 2
id: farrell-jones-conjecture-for-all-groups
kind: claim
root: true
title: "Every group satisfies the full Farrell-Jones conjecture"
distinct_from:
  full-farrell-jones-for-fixed-two-generator-all-group-tester: "That is the same assertion for one universal group. It is equivalent to this one by an established reduction; this page is the conjecture itself."
  farrell-jones-groups-inheritance: "That lists the ways to build new groups with the property from old ones. This asks for all groups."
---

**OPEN.** The conjecture is due to F. T. Farrell and L. E. Jones (1993). W. Lück gave the full form that is used here. This page is bookkeeping: the question, where the state of knowledge is written down, and what was tried.

## In plain words

From a group `G` and a ring `R` one builds the group ring `RG`. Its algebraic K-theory and L-theory decide, for example, when two spaces with fundamental group `G` are the same up to deformation. These theories are very hard to compute. The conjecture says that they can always be put together from those of the simplest subgroups: the ones that are finite or contain an infinite cyclic group with finite index.

## Precise statement

A group is in the class `FJ` if it satisfies the conjecture in K-theory and in L-theory with coefficients in additive categories, in K-theory also with coefficients in higher categories, and all this also for its wreath products with finite groups (Conjecture 8.10 in W. Lück, *Survey on the Farrell-Jones Conjecture*, https://arxiv.org/abs/2507.11337). **Conjecture.** *Every group is in `FJ`.*

## What is known

- **Which groups:** the table in `notes/farrell-jones-status.md`, with a source for each entry. Hyperbolic groups and their limits are in `FJ`. Open in general are, among others, the amenable groups, already the elementary amenable ones, `Out(F_n)` for `n >= 3`, Artin groups, and Thompson's groups.
- **How to build more:** `farrell-jones-groups-inheritance`.
- **One group decides everything:** `full-farrell-jones-fixed-two-generator-all-group-tester`. There is one finitely presented group with two generators that is in `FJ` exactly if every group is.
- **What would follow:** the Novikov conjecture for all groups, `novikov-conjecture-for-all-groups`.
- **What experts expect:** no counterexample is known. W. Lück and T. Schick (https://arxiv.org/abs/2612.09636, December 2026) tend to believe that the Novikov conjecture is not true for all groups, and know no promising strategy against the stronger conjecture of Farrell and Jones.

A web search on 16 December 2026, read in excerpts, found neither a proof nor a counterexample.

## Attempts

- **Reach the universal group by the known constructions.** Dead for a simple reason: every group would then lie in a member of the class that is built, so one would have proved the conjecture for all groups at once. Details on `full-farrell-jones-for-fixed-two-generator-all-group-tester`.
- 16 December 2026: the state of the literature was written down (the table above). No road to the full conjecture was tried after that, and nobody here works on it now.
