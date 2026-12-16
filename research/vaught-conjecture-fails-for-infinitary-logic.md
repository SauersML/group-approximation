---
rg: 2
id: vaught-conjecture-fails-for-infinitary-logic
kind: claim
title: "Some sentence of L_(omega_1, omega) has exactly aleph_1 countable models up to isomorphism and no perfect set of pairwise nonisomorphic ones (Ackerman, Freer, Knight, Lean proof registered)"
---
**Source.** Nathanael L. Ackerman, Cameron Freer and Robin W. Knight: *A counterexample to Vaught's Conjecture for L_(ω1,ω)*, <https://hexagonmath.org/abs/2610.00188v1>, 11 October 2026; also [arXiv:2610.15217](https://arxiv.org/abs/2610.15217). Lean: [`PalomarChallenge.independent_challenge`](https://github.com/cameronfreer/vaught-conjecture-palomar/blob/032ccb7a25b0ff6227128aa0aeba549c5901ea9a/Palomar/Challenge.lean), registered as [PALOMAR-2026-10-07-000001](https://palomar-registry.org/entry?id=PALOMAR-2026-10-07-000001&version=1) on 7 October 2026.

**Status.** Reported, with a Lean proof. We know of no refereed version. Hexagon marks the text "Primarily human-written text. Human understanding: all parts". The construction follows an unpublished draft of Knight; Freer carried out the Lean proof with AI coding agents. The registry records that its own run accepted the Lean proof, with two further proof checkers; the only reviewer it names is an AI model, with the outcome "neutral". The paper states three propositions (4.32, 4.34 and 4.35) without proof and refers to Lean for them, so as far as we saw only the Lean proof is complete.

**What we checked** (16 December 2026). We read the Lean statement with its definitions, the registry entry, the introduction of the paper, and its main theorem, 4.36, with the propositions that it rests on. We did not run Lean and did not check the proof.

## Statement

There are a countable relational language and a sentence `φ` of the logic `L_(ω1,ω)` (countable conjunctions and disjunctions, finitely many quantifiers in a row) such that

1. `φ` has exactly `ℵ_1` countably infinite models up to isomorphism, and no finite model;
2. there is no nonempty perfect set of models of `φ` on the natural numbers in which no two are isomorphic.

This disproves Vaught's conjecture in the form for `L_(ω1,ω)`. No assumption about the continuum hypothesis is made.

**Ordinary first-order logic.** This claim does not decide the conjecture for first-order theories; the registry entry says: "This is not a counterexample to the first-order Vaught conjecture." Two later papers of December 2026 report counterexamples in first-order logic, see `first-order-vaught-conjecture-is-false`. The first carries this example over; the second combines ideas from the first with a simpler infinitary example.

## What it gives us

- One infinitary sentence can have uncountably many countable models up to isomorphism without a perfect set of pairwise nonisomorphic ones. If the continuum hypothesis fails, the number of models lies strictly between countable and the continuum. If it holds, `ℵ_1` is the continuum, and only the statement on perfect sets says something.
- Isomorphism of countable structures is an orbit relation of the group of all permutations of the natural numbers. So the topological Vaught conjecture, the same dichotomy for Borel actions of Polish groups, fails for this group as well.
