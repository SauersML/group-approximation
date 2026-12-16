---
rg: 2
id: universal-group-with-three-relators
kind: claim
title: "Some group with 2 generators and 3 relators contains every finitely presented group, and triviality is undecidable for 2 generators and 4 relators (Ren, Lean proof registered)"
distinct_from:
  universal-fp-group-with-thirteen-relators: that is the earlier bound of 13 relators from the same contributor; this lowers it to 3 and adds an Adian-Rabin family and torsion-free groups.
---
**Source.** Contributed by Qiuyu Ren: *Three-Relator Universal Group, Four-Relator Adian-Rabin Family, and Unrecognizability of #^2(S^2 x S^2)*, <https://hexagonmath.org/abs/2611.00112v1>, 5 November 2026. Lean: [`SmallPresentationStatements.lean`](https://github.com/32805433/Small-Groups/blob/4a302a9ce13b5aa39f1db413df511be39df4ef31/SmallPresentationStatements.lean), registered as [PALOMAR-2026-11-05-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-11-05-000002&version=1).

**Status.** Reported; the four statements on groups have a Lean proof. Not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". The source says that text and Lean proof were developed with assistance from OpenAI language models under Ren's direction. The registry records that its own run accepted the Lean proof.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2, the four Lean statements with their definitions, and the registry entry. We did not run Lean and did not check the proof.

## Statement

A group is *universal* if it contains a copy of every finitely presented group.

1. There is a universal group with a presentation on 2 generators and 3 relators. Its abelianization is `Z`, and one of the two generators normally generates it.
2. There is a computable sequence of presentations on 2 generators and 4 relators for which no algorithm decides which of them present the trivial group, and every nontrivial group in the sequence is universal.
3. There is a torsion-free group with 2 generators, 4 relators and undecidable word problem. Its abelianization is `Z`, and one of the two generators normally generates it.
4. There is a computable sequence of presentations on 2 generators and 5 relators of torsion-free groups for which no algorithm decides triviality.

**In the paper only, not in Lean.** For every `n ≥ 2` no algorithm recognises the connected sum of `n` copies of `S^2 × S^2` among closed four-manifolds, neither up to homeomorphism nor up to diffeomorphism.

**Earlier steps.** V. V. Borisov (1969) had a finitely presented group with 12 relators and undecidable word problem. M. Kegel, S. Y. Li and Q. Ren, *Small undecidable groups and unrecognizable 4-manifolds*, arXiv:2609.10461v1, 9 September 2026, went down to 3 generators and 9 relators, and for undecidable triviality to 4 generators and 11 relators and to 2 generators and 10 relators. These three statements have a Lean proof, registered as [PALOMAR-2026-09-22-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-09-22-000002&version=1); we read the statements and did not run it. The sentence on Borisov is from their introduction.

## What it gives us

- It replaces the 13 relators of `universal-fp-group-with-thirteen-relators`.
- Every property that passes to subgroups and fails for some finitely presented group fails for this one group with 3 relators. With `finitely-presented-nonsofic-group-exists`: some group with 2 generators and 3 relators is not sofic.
- By point 2, no such property can be decided from presentations with 2 generators and 4 relators if the trivial group has it. Soficity is an example.
- Presentations with one or two relators are not covered.
