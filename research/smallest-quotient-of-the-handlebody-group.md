---
rg: 2
id: smallest-quotient-of-the-handlebody-group
kind: claim
title: "Reported: for genus at least three the smallest nonabelian finite quotient of the handlebody group is PSL_g(2) (Goel)"
---
**Source.** Contributed by Dave Goel: *The smallest non-abelian finite quotient of the handlebody group is PSL_g(2)*, <https://hexagonmath.org/abs/2612.00846v1>, 8 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: some parts"; the source says that the work was done overwhelmingly by AI models steered by Goel, who takes responsibility for it.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2 and the introduction. We did not check the proof.

## Statement

Let `V_g` be the handlebody of genus `g`, and consider its mapping class group, with or without the classes that reverse orientation.

- `g ≥ 3`: the smallest nonabelian finite quotient is `PSL_g(2)`, and it is the only one of its order. It is also the smallest nonnilpotent and the smallest nonsoluble one. Every map onto it factors through the outer automorphism group of the free group of rank `g`. The commutator subgroup of the orientation-preserving group is perfect and has index two, and no finite quotient is soluble and nonabelian.
- `g = 2`: the smallest nonabelian quotient is the symmetric group `S_3`, the smallest nonsoluble one is `A_5`.
- `g = 1`: the orientation-preserving group is abelian; with orientation-reversing classes the smallest nonabelian quotient is `S_3`.

**The question.** Part 1 of Problem 24 in the problem list on handlebody groups by Andrew, Hensel, Hughes and Wade. The list of all finite simple quotients stays open.

## What it gives us

- For `g ≥ 3` every quotient of the orientation-preserving group of order at most that of `PSL_g(2)` kills the twists about meridians. Larger ones need not: for every `g ≥ 2` there are infinitely many finite simple quotients in which they survive (Theorem 1.5).
