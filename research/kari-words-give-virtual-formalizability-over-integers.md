---
rg: 2
id: kari-words-give-virtual-formalizability-over-integers
kind: route
title: Regroup along mZ so that every block permutation is sitewise up to a translation and every partial shift is linear up to a sitewise permutation
target: reversible-binary-automata-over-integers-virtually-formalizable
requires:
  - reversible-automata-over-integers-are-block-permutation-words
  - sitewise-pairs-over-prime-fields-are-stably-formalizable
  - structurally-reversible-automata-are-formalizable
artifacts:
  - research/artifacts/partitioned-and-regrouped-formalizability-2026-09-12.md
---

Artifact, Sections 2.3 and 3.
1. Regroup along `mZ`, where `m` is a common multiple of all interval lengths; each block of `mZ` is then
   a union of intervals of every aligned partition. An aligned block permutation is sitewise on blocks of at least two bits, so with no identity track it is a formal pair (second
   prerequisite, for `n >= 2`). A one-bit sitewise permutation is affine.
2. An offset block permutation is conjugate to an aligned one by a regrouped translation, a linear
   automaton with a linear inverse. A partial shift is linear, with linear inverse, after conjugation by a
   sitewise permutation: the cells are binary, so every factor of the alphabet of blocks has a power of 2
   of symbols and can be identified with a power of `F_2`. This stays true along a larger `mZ`.
3. Formal pairs compose (third prerequisite), so the whole word is a formal two-sided pair over `mZ`.
