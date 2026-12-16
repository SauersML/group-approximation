---
rg: 2
id: universal-kahler-group-exists
kind: claim
title: "Reported: the fundamental group of some smooth complex projective surface contains every finitely presented group (Peng)"
distinct_from:
  universal-fp-group-with-thirteen-relators: that is a universal finitely presented group with a short presentation; this is one that is the fundamental group of a smooth projective surface.
---
**Source.** Contributed by Xuyang Peng: *A universal Kähler group*, <https://hexagonmath.org/abs/2612.02782v1>, 16 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.3, Corollary 1.2 and the introduction. We did not check the proof.

## Statement

There is a smooth connected complex projective surface `S` such that `π_1(S)` contains a copy of every finitely presented group (Theorem 1.1). The word problem of `π_1(S)` is complete among the computably enumerable problems, so it is undecidable (Corollary 1.2).

The paper names Kapovich's conjecture that every finitely presented group is a subgroup of some Kähler group, and Putman's question on the word problem for smooth projective varieties.

## What it gives us

- If it holds, every property that passes to subgroups and fails for some finitely presented group fails for the fundamental group of a smooth projective surface. By `finitely-presented-nonsofic-group-exists` this gives a smooth projective surface whose fundamental group is not sofic.
- Being a Kähler group restricts a group itself (its first Betti number is even), but puts no restriction on its finitely presented subgroups.
