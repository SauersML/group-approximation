---
rg: 2
id: finite-groups-with-late-first-homology
kind: claim
title: "Reported: for every N there is a nontrivial finite group G with H^i(G, Z) = 0 for 1 <= i <= N + 1 (Boehmler and Marczinzik)"
---
**Source.** Contributed by Bernhard Boehmler: *Initial vanishing of integral cohomology of finite groups*, <https://hexagonmath.org/abs/2612.01679v1>, 13 December 2026, Theorem 1.1. The author writes there that it is joint work with René Marczinzik and that a version written by humans is planned.

**Status.** Reported, not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". The author says that an AI system found the proof of the main theorem.

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

**Theorem 1.1 (reported).** For every `N ≥ 1` there is a nontrivial finite group `G` with `H^i(G, Z) = 0` for `1 ≤ i ≤ N + 1`. The action on `Z` is trivial.

**The same in homology** (Section 1 of the source, "The coefficients"). For a finite group `G` and `i ≥ 1` one has `H^(i+1)(G, Z) ≅ H^i(G, Q/Z) ≅ Hom(H_i(G, Z), Q/Z)`, and `H^1(G, Z) = 0`. A finite abelian group `A` is trivial exactly when `Hom(A, Q/Z) = 0`. So the condition on `G` says exactly that `H_i(G, Z) = 0` for `1 ≤ i ≤ N`.

**Consequence.** If the theorem holds, then for every `N ≥ 2` there is a nontrivial finite perfect group with trivial Schur multiplier whose integral homology vanishes in all degrees from 1 to `N`, because `H_1(G, Z)` is the abelianization and `H_2(G, Z)` the Schur multiplier.

## What it answers, by the source

Is there a number `b` such that every nontrivial finite group has nonzero integral cohomology in some degree from 1 to `b`? The source refers to Adem and to Milgram for the same question in homology. If the theorem holds, the answer is no.
