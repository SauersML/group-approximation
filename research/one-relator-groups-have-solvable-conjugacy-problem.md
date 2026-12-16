---
rg: 2
id: one-relator-groups-have-solvable-conjugacy-problem
kind: claim
title: "Reported: the conjugacy problem is solvable for one-relator groups, by one algorithm for all finite one-relator presentations (Gillis)"
---
**Source.** Contributed by Conan Gillis: *The conjugacy problem for one-relator groups*, <https://hexagonmath.org/abs/2612.02948v2>, version 2 of 16 December 2026, Theorem A.

**Status.** Reported. The text calls itself a "research draft" and is not refereed. Hexagon marks it "Primarily AI-generated text. Human understanding: no parts". The author writes there that the work is the result of a long collaboration with ChatGPT Astra, that several LLM instances have checked it, that it has not been formalized, and: "If correct, a human-written version will be forthcoming."

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

**Theorem A (reported).** There is an algorithm with the following input and output. The input is a finite alphabet `Σ` and words `w, u, v` in `Σ` and its inverses. Let `G = ⟨Σ | w⟩`. The algorithm decides whether `u` and `v` are conjugate in `G`, and if they are, it gives a conjugating element. If `u` and `v` have infinite order in `G`, it also decides whether some nonzero powers of them are conjugate.

## What it answers

This is Problem 3.34 of the [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026 (D. I. Moldavanskii: "The conjugacy problem for groups with a single defining relation"), which the Notebook lists as well known and without an answer. If the theorem holds, the problem is solvable, and uniformly in the presentation.

## What the proof uses, by the source

- An induction along Magnus splittings, with annular diagrams cut along corridors. Conjugacy and information on Magnus subgroups are computed together (Theorem B there).
- Two results of a recent preprint of O. Kharlampovich and A. Miasnikov on one-relator groups (arXiv:2612.24512): Theorem 4.1 and Corollary 6.2 of the paper cited as [KMb26]. The present theorem is therefore only as safe as these.
- The counting argument is adapted from a manuscript of OpenAI, cited as [OAI26], whose combination theorem excludes Baumslag-Solitar subgroups; here they are allowed.
