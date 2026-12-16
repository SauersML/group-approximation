---
rg: 2
id: four-sphere-is-not-recognizable
kind: claim
title: "Reported: no algorithm decides whether a triangulated closed four-manifold is homeomorphic to the four-sphere (Peng)"
distinct_from:
  universal-group-with-three-relators: that is about small presentations of groups, with a remark on connected sums of S^2 x S^2; this is about recognising the four-sphere itself.
---
**Source.** Contributed by Xuyang Peng: *Topological unrecognizability of the four-sphere*, <https://hexagonmath.org/abs/2612.02090v1>, 14 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2, Corollary 1.3 and the introduction. We did not check the proof.

## Statement

No algorithm decides whether a finite simplicial complex that triangulates a closed connected orientable four-manifold with the integral homology of the four-sphere is homeomorphic to the four-sphere (Theorem 1.1).

More precisely (Theorem 1.2): there are finitely presented groups `Q` and `K`, both with undecidable word problem, and an algorithm that turns a word `w` in the generators of `Q` into such a triangulated manifold `M_w`. If `w = 1` in `Q`, then `M_w` is homeomorphic to the four-sphere. Otherwise the fundamental group of `M_w` contains a copy of `K`.

The same holds with any fixed closed connected PL four-manifold in place of the four-sphere (Corollary 1.3).

The paper names Problem 4.53 of the K3 problem list and Question 1.4 of Bastl et al. as the question. Recognition up to PL homeomorphism or diffeomorphism is a separate question there.

## What it gives us

- Triviality is already undecidable among fundamental groups of homology four-spheres.
- It improves the topological statement quoted in `universal-group-with-three-relators`, which is about connected sums of copies of `S^2 x S^2`.
