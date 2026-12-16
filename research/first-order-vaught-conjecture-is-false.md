---
rg: 2
id: first-order-vaught-conjecture-is-false
kind: claim
title: "Some complete decidable first-order theory of graphs has exactly aleph_1 countable models up to isomorphism and no perfect set of pairwise nonisomorphic ones: Vaught's conjecture is false (Conant, Freitag, Harrison-Trainor, Terry; Ackerman, Freer, Knight; Lean proof)"
---
**Sources.**

- Contributed by Gabriel Conant, James Freitag, Matthew Harrison-Trainor and Caroline Terry: *Vaught's conjecture is false*, <https://hexagonmath.org/abs/2612.01919v1>, 14 December 2026. Theorem 1.1 there carries every counterexample in the logic `L_(ω1,ω)` over to first-order logic; it is applied to the example in `vaught-conjecture-fails-for-infinitary-logic`.
- Contributed by Nathanael L. Ackerman, Cameron E. Freer and Robin W. Knight: *A short counterexample to the first-order Vaught conjecture*, <https://hexagonmath.org/abs/2612.02175v1>, 15 December 2026. It says that the first paper gave the first disproof, and combines ideas from it with a simpler infinitary example. Lean: [`comparator/GraphChallenge.lean`](https://github.com/cameronfreer/vc-simpler/blob/5e67e88fe71fd8832ba5c23deeff1758cb90b9d5/comparator/GraphChallenge.lean), `GraphChallenge.Statement`.

**Status.** Reported, with Lean proofs. Neither paper is refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts" for both. By their own words ChatGPT 6.3 Astra had most of the ideas of the first paper and wrote it, and GPT Astra 6.3 wrote most of the second; the first group announces a more readable version, the second one written by humans. The README of the second project says that its theorem was checked with Lean and three further proof checkers.

**What we checked** (16 December 2026). We read the Lean statement of the second paper with all its definitions, the first page of both papers and the short last step of the Lean proof. Scripts followed the imports of the proof through 395 files of the project and 121 files of the library TauCeti and found no `sorry` and no added axiom. We did not run Lean and did not check the proofs. We did not read the Lean files of the first paper.

## Statement

**Theorem.** There is a complete first-order theory `T` in the language of graphs, with one binary relation, such that

1. `T` has exactly `ℵ_1` countable models up to isomorphism;
2. every nonempty perfect set of models of `T` on the natural numbers contains two different ones that are isomorphic;
3. every model of `T` is an infinite simple graph of diameter 3;
4. `T` is decidable, has a computable set of axioms of the form `∀∃`, and has only countably many complete types in finitely many variables;
5. every homomorphism between models of `T` is an elementary embedding.

Points 1 and 2 disprove Vaught's conjecture in the form with perfect sets: a complete theory in a countable first-order language with uncountably many countable models has a perfect set of pairwise nonisomorphic ones.

**The size of the continuum.** If the continuum hypothesis fails, the number of countable models of `T` lies strictly between countable and the continuum. If it holds, `ℵ_1` is the continuum, and only the statement on perfect sets says something.
