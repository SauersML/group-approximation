---
rg: 2
id: class-two-groups-beyond-radical-rings
kind: claim
title: "Reported: some torsion-free nilpotent groups of class two are multiplicative groups of left braces but not adjoint groups of radical rings (Caranti)"
---
**Source.** Contributed by Andrea Caranti: *A nilpotent group of class two that is the multiplicative group of a left brace but not the adjoint group of a radical ring*, <https://hexagonmath.org/abs/2612.00298v1>, 3 December 2026. The byline of the text is "Claude (Opus 5.5), on prompts by A. Caranti".

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts"; the source says that Claude generated the manuscript from Caranti's prompts, and that Caranti checked its general structure and some details in full.

**What we checked** (16 December 2026). We read Theorem 1.2, Corollary 1.3 and the introduction. We did not check the proof.

## Statement

There are continuum many pairwise nonisomorphic torsion-free nilpotent groups `G` of class two and Hirsch length three such that `G` is the multiplicative group of a left brace, but not isomorphic to the adjoint group of a radical ring (Theorem 1.2). In a radical ring the adjoint group is the ring with the operation `a + b + ab`.

The groups are not finitely generated. They cannot be, because by a theorem of Ault and Watters every finitely generated nilpotent group of class two is such an adjoint group.

The group of Hales and Passi is not the adjoint group of a radical ring either (Corollary 1.3).

**The question.** Problem 33 in Vendramin's list on skew braces, recorded as open by Cedó, Jespers and Okniński. Problem 32, whether every nilpotent group of class two is the multiplicative group of a left brace, is not answered.

## What it gives us

- A theorem on finitely generated groups that fails for countable ones: conditions at infinitely many primes force the ring product to be half the commutator map, and that is impossible at the prime 2. Compare `nilradical-kourovka-10-19` on adjoint groups.
