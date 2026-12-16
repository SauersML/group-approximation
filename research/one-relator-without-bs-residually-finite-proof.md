---
rg: 2
id: one-relator-without-bs-residually-finite-proof
kind: route
title: "Hyperbolic by the first theorem, virtually special by the second, and right-angled Artin groups are linear over Z"
target: one-relator-groups-without-bs-are-residually-finite
requires: 
  - one-relator-groups-without-bs-are-hyperbolic
  - hyperbolic-one-relator-groups-are-virtually-special
---
This is Section 18.1 of OpenAI, [*Virtual compact specialness of hyperbolic one-relator groups*](https://github.com/openai/math/tree/main/preprints/Virtual-compact-specialness-of-hyperbolic-one-relator-groups-September-25-2026), 25 September 2026, in our words, with the step through
right-angled Coxeter groups written out.

By `one-relator-groups-without-bs-are-hyperbolic` the group `G` is hyperbolic. By part 1 of
`hyperbolic-one-relator-groups-are-virtually-special` it has a finite-index subgroup `H = pi_1(C)`, where `C` is a compact
nonpositively curved cube complex with a local isometry to the Salvetti complex of a right-angled Artin group `A`. A local
isometry between nonpositively curved cube complexes is injective on fundamental groups, so `H` embeds in `A`.

Right-angled Artin groups embed in right-angled Coxeter groups (Davis and Januszkiewicz; Hsu and Wise), and these are linear
over `Z` by their standard reflection representation, whose matrix entries for right-angled groups can be taken in `Z`. So `H`
is a subgroup of some `GL_n(Z)`. The representation of `G` induced from `H` has degree `n [G:H]` and integer matrices. It is
faithful: an element `g` that acts trivially keeps the block of the coset `H` in its place, so `g` lies in `H`, and it acts
trivially on this block, which is the given faithful representation of `H`, so `g = 1`. So `G` embeds in `GL_N(Z)` with
`N = n [G:H]`.

Subgroups of `GL_N(Z)` are residually finite: reduce modulo `m`.
