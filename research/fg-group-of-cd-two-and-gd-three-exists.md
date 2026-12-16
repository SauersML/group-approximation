---
rg: 2
id: fg-group-of-cd-two-and-gd-three-exists
kind: claim
title: There is a finitely generated residually finite group of integral cohomological dimension 2 and geometric dimension 3
distinct_from:
  eilenberg-ganea-conjecture: that is the conjecture; this is a counterexample to it.
  raag-height-kernel-gd-three-criterion: that covers every finite acyclic non-contractible flag 2-complex but rests on the theorem on nonsingular systems over arbitrary groups; this is one group, with a proof that does not use that theorem.
  bestvina-brady-poincare-kernel-has-geometric-dimension-three: that is about any flag triangulation of a spine of the Poincaré homology sphere; this is about the kernel for one explicit presentation complex, with an independent proof.
---

**Statement.** There is a finitely generated residually finite group `G` with `cd_Z G = 2` and `gd G = 3`.

One may take `G` to be the kernel of the map `A_L -> Z` that sends every standard generator to 1, where `A_L`
is the right-angled Artin group of a finite acyclic flag triangulation `L` of the presentation complex of
`<x, y | x^2 = y^5, x^2 = (x y^-1)^3>`. No 2-dimensional classifying space for this `G` exists, whatever the
number of its cells.

**Status (checked 2026-12-15).** Theorem 1.1 of an unrefereed preprint, cited in
`fg-group-of-cd-two-and-gd-three-exists-citation`. It refutes `eilenberg-ganea-conjecture`.

**What it leaves open.** `G` is not finitely presented, because `L` is not simply connected. No finitely
presented group with these dimensions was found in the searches of 2026-12-15.
