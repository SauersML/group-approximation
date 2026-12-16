---
rg: 2
id: thompson-f-is-not-sofic
kind: claim
title: Thompson's group F is not sofic
refuted_by:
  - thompson-f-is-sofic
distinct_from:
  thompson-f-is-not-amenable: that is nonamenability, which a sofic F could satisfy; this is the stronger statement that F has no sofic approximations, which implies it.
  thompson-v-not-sofic: that is nonsoficity of V, which this claim implies because F <= V; the converse is not known.
  thompson-f-relator-system-stable-in-permutations: that is the finitary permutation form posed by Arzhantseva and Paunescu; this is the group statement, equivalent to it.
---

**REFUTED (2026-12-15)** by `thompson-f-is-sofic` (arXiv:2610.25415, an unrefereed 2026 preprint). The statement and notes below are kept as history.

Thompson's group `F` admits no sofic approximation.

**Equivalent forms** (`thompson-f-sofic-iff-relator-system-unstable`):
- the two relators of `F` are stable in permutations;
- almost-solutions of the two relators almost commute, uniformly in the size;
- `F` is permutation stable.

**Consequences.** This claim makes `V` nonsofic (`thompson-v-not-sofic-from-f-not-sofic`) and `F`
nonamenable. It would give a nonsofic group with the Haagerup property, so no Kazhdan compression
mechanism can prove it (`a-t-menable-groups-have-no-rigid-compression-defect`).

## Attempts

- Through `thompson-f-not-sofic-from-not-hyperlinear` (waits on `thompson-f-is-not-hyperlinear`) and `thompson-f-not-sofic-from-relator-stability` (waits on `thompson-f-relator-system-stable-in-permutations`). The relator-stability form is proved equivalent in `research/artifacts/thompson-f-soficity-as-relator-stability-2026-09-12.md`, section 3.
