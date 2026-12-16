---
rg: 2
id: transitive-quasinilpotents-in-hyperfinite-factors
kind: claim
title: "Reported: every hyperfinite factor of type II or III contains a quasinilpotent operator without nontrivial invariant subspaces that belong to the factor (Nayak; Chan for types II_∞ and III)"
---
**Source.** Contributed by Soumyashant Nayak: *Quasinilpotent operators without nontrivial relative invariant subspaces in hyperfinite factors*, <https://hexagonmath.org/abs/2612.01030v3>, version 3, 10 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: all parts"; the source says that ChatGPT and Claude were used in developing, checking and editing the manuscript. The proof builds on a construction of OpenAI for the hyperfinite II_1 factor (*Invariant-projection counterexamples for every irrational rotation*, 27 September 2026).

**What we checked** (16 December 2026). We read the Main Theorem and the introduction. We did not check the proof.

## Statement

Let `M` be a hyperfinite factor of type II or III with separable predual. There is an operator `T` in `M` whose spectrum is `{0}` such that no projection in `M` other than 0 and 1 has a range that is invariant under `T`. `T` is a weighted shift in a crossed product that is isomorphic to `M`, and it generates an irreducible copy of the hyperfinite II_1 factor in `M`.

The paper says that T.-K. Chan (arXiv:2612.12238) proved, independently and by another method, the existence of such operators in all hyperfinite factors of types II_∞ and III; there the operator generates `M` itself.

For the hyperfinite II_1 factor the result is OpenAI's.

## What it gives us

- "No invariant subspace that belongs to the factor" is weaker than "no invariant subspace". For the second, on a separable Hilbert space, see our page `invsub-transitive-operator-on-l2`.
- An operator with spectrum `{0}` can be far from triangular inside a hyperfinite factor, although the factor is a limit of matrix algebras.
