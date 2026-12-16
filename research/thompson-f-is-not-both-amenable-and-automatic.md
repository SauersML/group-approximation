---
rg: 2
id: thompson-f-is-not-both-amenable-and-automatic
kind: claim
title: Thompson's group F is not both amenable and automatic
distinct_from:
  thompson-f-is-not-amenable: that is one disjunct alone, the non-amenability of F; this is the disjunction that F is non-amenable or not automatic, which follows from either answer of that kind
  thompson-f-is-not-automatic: that is the other disjunct alone; this is the disjunction, the consequence Zaremsky attaches to Problem 4.1
---

**ESTABLISHED (2026-12-15)** through `thompson-f-not-amenable-and-automatic-if-nonamenable`. `F` is not amenable. Whether `F` is automatic stays open. This rests on OpenAI's proof that `F` is not amenable, a preprint with a Lean proof.

Richard Thompson's group `F` is non-amenable, or `F` has no automatic
structure (or both).

This is the consequence named in the parenthetical of Zaremsky Problem 4.1
(`zaremsky-4-01-amenable-automatic-contractible-rips`). It follows from either
disjunct (routes `thompson-f-not-amenable-and-automatic-if-nonamenable` and
`thompson-f-not-amenable-and-automatic-if-not-automatic`) and from a yes answer
to Problem 4.1 (route `thompson-f-not-amenable-and-automatic-via-rips`).

## Attempts

- 2026-09-13 (lane z4-01-amen-auto-rips): via Problem 4.1. The input about `F`
  is established (`thompson-f-has-no-contractible-rips-complex`); the open part
  is the theorem about amenable automatic groups,
  `amenable-automatic-groups-have-contractible-rips-complexes`. A weaker
  sufficient theorem is "every torsion-free amenable automatic group has finite
  cohomological dimension", since `F` is torsion-free of infinite
  cohomological dimension.
