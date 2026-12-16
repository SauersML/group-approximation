---
rg: 2
id: cowling-conjecture-for-almost-connected-groups
kind: claim
title: "Reported: a locally compact group with amenable component group has the Haagerup property if and only if it is weakly amenable with constant one (Arhancet)"
---
**Source.** Contributed by Cédric Arhancet: *Weak amenability and Cowling's conjecture for almost connected groups*, <https://hexagonmath.org/abs/2610.00628v2>, version 2, 29 October 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: some parts"; the source says that AI tools were used for polishing, discussion and feedback.

**What we checked** (16 December 2026). We read Theorems 1 to 3 and the introduction. We did not check the proof.

## Statement

Let `G` be a locally compact group and `G_0` its identity component.

1. If `G/G_0` is amenable, then `G` has the Haagerup property if and only if `G` is weakly amenable with Cowling-Haagerup constant 1 (Theorem 2). This covers all connected Lie groups and all almost connected groups.
2. If `G` is a connected Lie group, then `G` is weakly amenable if and only if every simple factor of a Levi decomposition is compact, or has real rank one and commutes with the solvable radical. The constant of `G` is then the product of the constants of the simple factors (Theorem 1).
3. If `G/G_0` is amenable and `Z` is a closed central subgroup, then `G` and `G/Z` have the same constant (Theorem 3).

## What it gives us

- For a discrete group Theorem 2 by itself says nothing new: there `G_0` is trivial, and `G/G_0 = G` is assumed amenable. Whether the Haagerup property and weak amenability with constant 1 are related for discrete groups is another question.
- For a lattice in a connected group, dividing by a subgroup that is central in the ambient group keeps the constant. If the constant is 1, both groups have the Haagerup property (Corollary 7.5).
