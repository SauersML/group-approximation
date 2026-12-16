---
rg: 2
id: model-companions-of-fields-with-group-actions
kind: claim
title: "Reported: for a finitely generated group G, the theory of fields with an action of G has a model companion if and only if G is finite or free (Peng)"
---
**Source.** Contributed by Xuyang Peng: *Model companions of fields with finitely generated group actions*, <https://hexagonmath.org/abs/2612.02870v1>, 16 December 2026, Theorems 1.1 and 1.2 and Corollary 1.3.

**Status.** Reported, not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts" and says that GPT-6.3 Astra developed the proofs and wrote the manuscript.

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

A *`G`-field* is a field `K` with a homomorphism from `G` to `Aut(K)`, which need not be injective. It is *existentially closed* if every finite system of equations and inequations over `K` in elements and their `G`-translates that has a solution in a `G`-field extending `K` has one in `K`. The theory of `G`-fields has a model companion exactly when the existentially closed `G`-fields form an elementary class.

**Theorem 1.1 (reported).** Let `G` be a finitely generated group. The theory of `G`-fields has a model companion if and only if `G` is finite or free. For every prime `p` the same holds for the theory of `G`-fields of characteristic `p`.

**Theorem 1.2 (reported).** Let `G` be any group and `p` a prime. If the existentially closed `G`-fields of characteristic `p` form an elementary class, then every infinite finitely generated subgroup of `G` is free.

**Consequence.** If Theorem 1.2 holds and the theory of `G`-fields has a model companion, then `G` is locally finite or locally free (Corollary 1.3 there). Reason: the existentially closed `G`-fields of characteristic `p` then form an elementary class too, since extensions keep the characteristic, so Theorem 1.2 applies. If `H` is an infinite finitely generated subgroup and `X` a finite subset of `G`, then `⟨H, X⟩` is free by the theorem, and so is its subgroup `⟨X⟩`.

## The question and what was known, by the source

- Ö. Beyarslan and P. Kowalski asked whether an infinite finitely generated group must be free for this (*Galois actions of finitely generated groups rarely have model companions*, Bull. Lond. Math. Soc. 56 (2024), Question 4.6). They proved it for virtually free and for nilpotent groups.
- That finite and free groups have the property was known (Sjögren; Hoffmann and Kowalski).
- Yanagawa excluded all groups that contain a Baumslag-Solitar group `BS(m, n)` with `mn ≠ 0`.
- Finite generation is needed: the Prüfer groups have the property, and an infinite countable direct sum of copies of a group of prime order does not (Beyarslan and Kowalski).
