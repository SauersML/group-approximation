---
rg: 2
id: hyperlinear-fp-infinite-simple-group
kind: claim
title: Some finitely presented infinite simple group is hyperlinear
root: true
distinct_from:
  fp-simple-nonsofic-group: That asks for a finitely presented simple group which is NOT sofic; this asks for one which IS hyperlinear. The two are compatible, since a hyperlinear nonsofic simple group would satisfy both.
  leavitt-hyperlinear-branch-implies-thompson-v-hyperlinear: That records that the Leavitt hyperlinear branch would make Thompson's V hyperlinear; this is the existence question for any finitely presented infinite simple group, of which V is one candidate.
  nonhyperlinear-existence-is-two-generator-simple: That reduces the existence of a nonhyperlinear group to simple groups with arbitrary presentations; this asks for a positive certificate for a finitely presented simple group.
  fournier-facio-simple-factor-not-hyperlinear: That is the negative assertion for the specific simple factor of the Fournier--Facio construction; this is the positive existence statement over all finitely presented infinite simple groups.
---

**ESTABLISHED (2026-12-15)** through `hyperlinear-fp-simple-group-is-thompson-v`. Thompson's `V` is an example, and it is even sofic, by Chaudkhari, Juschenko and Muliarchyk, arXiv:2610.25415, a preprint. A second route, `hyperlinear-fp-simple-via-self-similar-amalgam`, gives another sofic example, an amalgam of two amenable groups, and uses published theorems only. A torsion-free example is not claimed.

There exists a finitely presented infinite simple group `S` whose
group von Neumann algebra embeds in `R^omega`, i.e. `S` is hyperlinear.
Preferred strengthenings, in order: `S` torsion-free; `S` sofic.

**Why it matters.**
- It is gate 1 of the positive branch for the Fournier--Facio group:
  `fournier-facio-nontrivial-quotients-contain-simple-wreath` makes any
  hyperlinear nontrivial quotient contain its simple factor.
- The same gate appears for the Leavitt fork through Thompson's `V`.
- A finitely presented infinite simple group is not residually finite and
  not LEF, so every known soficity or hyperlinearity certificate that runs
  through finite or amenable quotients fails for it.

**Evidence that it is open (not a complete literature verification).**
- Salo, arXiv:2103.15505 (abstract): resolving soficity of mapping class
  groups of mixing SFTs "in either direction would solve an open problem in
  geometric group theory", because Thompson's `V` embeds there.  So the
  soficity of `V` was open in 2021.
- `fp-simple-nonsofic-group` lists every Thompson-like finitely presented
  simple group in this graph with unknown sofic status.
- Arxiv abstract searches (sofic AND simple AND presented; hyperlinear AND
  simple; sofic AND Thompson; sofic AND lattice AND trees) returned no claim
  of such an example.

## Attempts

- **Limits in the space of marked groups.**  Dead: a finitely presented
  simple group is isolated, so it is a limit of hyperlinear groups only if it
  is hyperlinear.  See `fp-simple-groups-escape-soft-hyperlinear-permanence`.
- **Residual amenability, LEA, LEF.**  Dead: a residually amenable infinite
  simple group is amenable, and a finitely presented LEA group is residually
  amenable.  No finitely presented infinite simple amenable group is recorded
  here.
- **Amenable-edge tree splitting.**  This works (2026-12-16): `fp-simple-sofic-amalgam-of-amenable-groups`.  A finite graph of hyperlinear
  groups over amenable edge groups is hyperlinear
  (`amenable-edge-graph-corners-cannot-groupify-a-nonce-game`).  Le Boudec's
  finitely generated simple groups with locally finite vertex stabilizers show
  the route produces simple groups, but those are not finitely presented; see
  `fg-simple-hyperlinear-tree-group-not-finitely-presented`.  The remaining
  demand was a finitely presented example.  It forces finitely generated
  amenable edge groups.  An earlier version added "and finitely presented vertex groups"; this is
  false, and it had hidden the example.
- **Amenable orbit full groups (ex-fp-simple-sofic, 2026-09-12).**  Live, and
  the sharpest positive gate recorded.  Bounded piecewise translations of an
  essentially free measure-preserving amenable action form sofic groups
  (`amenable-orbit-full-group-subgroups-are-sofic`), so a finitely presented
  simple group realized there is sofic
  (`hyperlinear-fp-simple-via-amenable-orbit-full-group`).  No amenability of
  the group is needed.
  - Dead inside this certificate:
    - every group containing `V`
      (`stabilizer-rigid-groups-avoid-amenable-orbit-full-groups`);
    - every purely infinite alternating full group and Thompson's `T`
      (`no-proper-character-groups-avoid-amenable-orbit-full-groups`);
    - every infinite simple Kazhdan group
      (`kazhdan-subgroups-of-amenable-orbit-full-groups-are-rf`);
    - every IRS-rigid non-amenable group
      (`irs-rigid-nonamenable-groups-avoid-amenable-orbit-full-groups`).

    A non-amenable witness must have a nontrivial ergodic invariant random subgroup.
  - Two live instances, each waiting on one open finite-presentation claim:
    Labbé's Wang shift (`fp-simple-amenable-orbit-via-labbe-shift`, gated by
    `labbe-shift-derived-full-group-is-finitely-presented`) and the Penrose
    tiling group (`fp-simple-amenable-orbit-via-penrose-group`, gated by
    `penrose-derived-full-group-is-finitely-presented`).  Nekrashevych
    (arXiv:2509.05524, line 3362) expects full groups of such shift-invariant
    groupoids to be "rarely finitely presented"; that is a heuristic, and no
    obstruction is known.
- **Davis-complex lattices (sk-fp-sofic-d, 2026-09-13).** Recorded candidates, status unknown.
  Amir--Lazarovich, arXiv:2605.09493 (abstract), construct simple uniform lattices in products of
  trees and two-dimensional Davis complexes of right-angled Coxeter groups whose defining graph is
  an odd graph. They extend Burger--Mozes.
  - Their proper cocompact actions on contractible complexes make them finitely presented.
  - They have the Haagerup property, so none is Kazhdan.
  - The abstract says nothing about soficity. Like the Burger--Mozes groups, they are live
    candidates here only.
- **Finite-group models: template reduction (sk-trace-template, 2026-09-13, unreviewed).**
  Every hyperlinear or sofic model through finite groups concentrates, with weight at least
  `η²/4`, on large irreducible constituents in which some relator is non-scalar and every
  relator is nearly scalar (`fp-simple-models-concentrate-on-template-constituents`). Consequences:
  - There are no models through quotients of arbitrarily long direct products of quasisimple
    classical and abelian groups, over bounded-depth derived towers. Products of general linear
    groups are included (`fp-simple-groups-have-no-models-through-classical-products`).
  - Induced constituents and template orbits push down to primitive permutation groups whose
    relative minimal degree tends to `0` (`template-constituents-primitive-or-small-minimal-degree`).

  The remaining room is alternating type (`fp-simple-finite-group-models-reduce-to-alternating-constituents`,
  open).
