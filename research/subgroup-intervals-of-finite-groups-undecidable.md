---
rg: 2
id: subgroup-intervals-of-finite-groups-undecidable
kind: claim
title: "No algorithm decides whether a finite lattice is the lattice of subgroups between two finite groups (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Finite congruence lattices: characterization and undecidability*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Finite-Congruence-Lattices-Characterization-and-Undecidability-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** The input is the order table of a finite nonempty lattice `L`.
1. It is undecidable whether `L` is isomorphic to `[H, G] = {X : H <= X <= G}` for some finite group `G` and some subgroup `H`.
2. It is undecidable whether `L` is isomorphic to the lattice of all congruences of a finite algebra.
3. There is a lattice of smallest size that is not such a congruence lattice. It has more than seven elements and is described by explicit formulas that contain one Busy Beaver number.

**The question it answers.** Whether one can decide which finite lattices occur. The paper also gives a criterion by finite coloured graphs, so that a positive answer can always be found by search.

**What it gives us.**

-  Finite groups can hide an undecidable problem in their subgroups although each single group is finite: if `L` occurs as `[H, G]`, the order of the smallest such `G` is bounded by no computable function of the size of
  `L`. (With such a bound one could try all groups up to it.)
- The same holds for subgroups `H` of finite index in arbitrary groups, because such an interval is one in a finite group (see `some-finite-lattice-is-no-subgroup-interval`).
- This differs from the usual undecidability results on groups: the input is a finite table and not a presentation.
