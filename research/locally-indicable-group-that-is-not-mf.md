---
rg: 2
id: locally-indicable-group-that-is-not-mf
kind: claim
title: "There is a finitely generated locally indicable group that is neither MF nor hyperlinear"
distinct_from:
  locally-indicable-group-that-is-not-hyperlinear: "That group is not hyperlinear. Here one more letter t with t c t^-1 = c^2 excludes MF as well."
  left-orderable-group-that-is-not-mf: "Locally indicable is stronger than left-orderable. The short proof through simple groups there is not available here."
---

*Locally indicable* means that every nontrivial finitely generated subgroup has a nonzero homomorphism to `Z`.

**Theorem.** There is a finitely generated locally indicable group that is not MF and not hyperlinear.

**The group.** Take the group of `locally-indicable-group-that-is-not-hyperlinear`, replace the central infinite cyclic group `<c>` by a central copy `C` of `Z[1/2]` with `c = 1` in it, and add a stable letter `t` that doubles `C`. Then pass to a finitely generated subgroup.

**Why not through simple groups?** A finitely generated simple group that is MF is hyperlinear (`total-collapse-finite-test`), and this gives left-orderable groups that are not MF. But a nontrivial finitely generated locally indicable group maps onto `Z`. So it is never simple, and it always has a nontrivial hyperlinear quotient. Here the letter `t` makes the step from average errors to the operator norm.

**What stays open.** Bi-orderable groups.

**Status.** By hand, by an AI agent. Read by one fresh AI agent of the project (see `research-reviews/`), no human expert so far; not formalized.
