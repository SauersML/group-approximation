---
rg: 2
id: borel-amenable-iff-measure-hyperfinite
kind: claim
title: "Reported: a countable Borel equivalence relation is Borel amenable if and only if it is hyperfinite almost everywhere for every probability measure (Slutsky)"
---
**Source.** Contributed by Konstantin Slutsky: *Measure-hyperfiniteness and Borel amenability of countable Borel equivalence relations*, <https://hexagonmath.org/abs/2612.00062v1>, 1 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source says that the results were obtained by AI agents, that Slutsky organized them and claims no mathematical contribution.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2 and the introduction. We did not check the proof.

## Statement

Let `E` be a countable Borel equivalence relation on a standard Borel space.

1. `E` is Borel amenable if and only if it is measure-hyperfinite, that is, for every Borel probability measure it is hyperfinite on some set of full measure (Theorem 1.1).
2. For every countable ordinal `α ≥ 1`, `E` is `α`-amenable if and only if it is Borel amenable. So the hierarchy of Fréchet amenability has one level only (Theorem 1.2).
3. The union of an increasing sequence of Borel amenable countable Borel equivalence relations is Borel amenable (Theorem 1.2).

By the paper this answers the first question of Problem 9.12 (yes) and Problem 9.13 (no) in Kechris' book *The theory of countable Borel equivalence relations*, numbered as in its pre-publication version. **Still open there:** whether these relations are hyperfinite everywhere, without exceptional sets.

That Borel amenable implies measure-hyperfinite is the theorem of Connes, Feldman and Weiss. The converse is the new part.

## What it gives us

- Point 3 is a tool: amenability with Borel witnesses passes to increasing unions.
- Our proofs `char-p-lamp-realizations-with-invariant-measures-die-proof` and `co-amenable-hyperfinite-transfer-proof` use only the direction of Connes, Feldman and Weiss and do not depend on this report.
