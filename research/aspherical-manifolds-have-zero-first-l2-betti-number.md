---
rg: 2
id: aspherical-manifolds-have-zero-first-l2-betti-number
kind: claim
title: "Reported: closed aspherical manifolds of dimension at least three have first L2-Betti number zero, and so do finitely presented Poincare duality groups (Alderliefste, after OpenAI)"
distinct_from:
  singer-conjecture-in-dimension-four: that is OpenAI's theorem in formal dimension four; this is the reported extension of its argument to the first L2-Betti number in every dimension from three on.
---
**Source.** Contributed by Floris Alderliefste: *The first L²-Betti number of aspherical manifolds and Poincaré duality groups of dimension at least three*, <https://hexagonmath.org/abs/2611.01043v1>, 25 November 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source says that GPT-6 Astra found the reductions, that Claude wrote the text, and that one AI referee followed the main argument line by line. The main argument is OpenAI's (*The Singer conjecture in dimension four*, 25 September 2026); the source cites it and does not repeat it. No human has checked the paper, by its own words, and it asks to be cited with the condition that OpenAI's argument holds.

**What we checked** (16 December 2026). We read Theorems A, B and C, the definitions and the sections on credit and status. We did not check the proof.

## Statement

Let `n ≥ 3`.

- **Theorem A.** For every closed connected aspherical topological manifold of dimension `n`, and for every finite aspherical Poincaré complex of formal dimension `n`, orientable or not, the L2-Betti numbers in degrees `0`, `1`, `n-1` and `n` are zero.
- **Theorem B.** For every finitely presented Poincaré duality group of dimension `n` the L2-Betti numbers in degrees `1` and `n-1` are zero.
- **Theorem C** (OpenAI's argument, read for what it uses). Let `G` be a finitely presented torsion-free group with one end, with `H^2(G; F_2 G) = 0`, that does not split over a finite or a two-ended subgroup. Then the first L2-Betti number of `G` is zero.

The source says that the extension to all `n ≥ 3` was observed before, without proof, in a public comment of 10 October 2026. For closed aspherical 3-manifolds the result was known by geometrization (Lott and Lück).

## What it gives us

- In dimension three it gives all of Singer's conjecture, also for groups that are not known to be 3-manifold groups. Our page `virtually-rfrs-pd3-groups-are-3-manifold-groups` uses exactly this.
- In dimension four it says that only the middle degree can be nonzero, which is OpenAI's theorem, see `singer-conjecture-in-dimension-four`. For `n ≥ 5` it says nothing about the degrees from `2` to `n-2`.
- It agrees with the reported counterexample to Singer's conjecture in dimension seven (hexagon 2612.02336): there the nonzero numbers are in degrees three and four.
- Theorem C is a test for any finitely presented torsion-free group with positive first L2-Betti number: it has more than one end, or splits over a finite or two-ended subgroup, or has `H^2(G; F_2 G)` different from zero.
