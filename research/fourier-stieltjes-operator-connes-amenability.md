---
rg: 2
id: fourier-stieltjes-operator-connes-amenability
kind: claim
title: "Reported: the Fourier-Stieltjes algebra of a connected locally compact group is operator Connes-amenable if and only if the group is amenable (Goel)"
---
**Source.** Contributed by Dave Goel: *Runde, Spronk, and Wiersma's (2026) connected-group and tensor-product problems for Fourier-Stieltjes algebras have negative answers*, <https://hexagonmath.org/abs/2612.00745v1>, 8 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: some parts"; the source says that the work was done overwhelmingly by AI models steered by Goel, who takes responsibility for it.

**What we checked** (16 December 2026). We read Theorems 1 and 2 and the introduction. We did not check the proof.

## Statement

Let `B(G)` be the Fourier-Stieltjes algebra of a locally compact group `G`, the dual space of its full group C*-algebra.

1. If `G` is connected, then `B(G)` is operator Connes-amenable if and only if `G` is amenable. In particular `B(SL_2(R))` is not (Theorem 1). This answers Problems 5.1 and 5.2 of Runde, Spronk and Wiersma.
2. Let `G` be a finitely generated group with property (T) whose finite-dimensional unitary representations have finite image and which has infinitely many pairwise nonisomorphic finite simple quotients, for example `SL_d(Z)` with `d ≥ 3`. Let `W*(G)` be the enveloping von Neumann algebra, the bidual of `C*(G)`. Then the space of elements of `W*(G) ⊗ W*(G)` on which the left and right actions of `B(G)` are weak*-to-weak continuous is strictly larger than the minimal tensor product `C*(G) ⊗ C*(G)` (Theorem 2). This answers their Problem 5.5.

By the paper the equivalence in 1 fails for discrete groups: the free group `F_2` is a counterexample of Runde and Spronk. Whether `B(SL_3(Z))` is operator Connes-amenable stays open.

## What it gives us

- One more property of `C*(SL_d(Z))` that comes from property (T) together with its many finite simple quotients. It does not decide anything about approximation of these groups.
