---
rg: 2
id: smoothability-of-four-manifolds-is-undecidable
kind: claim
title: "Reported: no algorithm decides whether a closed topological four-manifold has a smooth structure (Peng)"
---
**Source.** Contributed by Xuyang Peng: *Undecidability of smoothability for topological four-manifolds*, <https://hexagonmath.org/abs/2612.02542v1>, 15 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2, Corollary 1.3, Lemma 1.4 and the introduction. We did not check the proof.

## Statement

Closed topological four-manifolds are given by finite certificates of Freedman and Zuddas. No algorithm that halts on every valid certificate of a closed connected oriented topological four-manifold `M` decides whether `M` has a smooth structure. This remains true if one demands that the Kirby-Siebenmann invariant is zero, that `H_1(M; Z)` is a fixed free abelian group and that the intersection form is a fixed odd indefinite form (Theorem 1.1).

One can fix a simply connected topological four-manifold `N` and vary a triangulated smooth four-manifold `A`: it is undecidable whether the connected sum of `N` and `A` is smoothable (Theorem 1.2).

The existence of a triangulation and of a PL structure is undecidable in the same sense (Corollary 1.3).

The paper names Question 1.6 of Bastl et al. as the question. The case of simply connected manifolds is separate there.

## What it gives us

- No computable criterion for smoothability exists for all closed four-manifolds, not even with the Kirby-Siebenmann invariant, `H_1` and the intersection form fixed as above.
- The proof uses a computable list of words in one finitely presented group. For one set of indices the word is trivial. For a disjoint set it maps to a central element of order two in some finite 2-group. No algorithm separates the two sets, and for other indices neither is claimed (Lemma 1.4). This use of finite quotients may help elsewhere.
