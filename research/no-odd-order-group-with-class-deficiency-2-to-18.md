---
rg: 2
id: no-odd-order-group-with-class-deficiency-2-to-18
kind: claim
title: "Reported: no finite group G of odd order has |G| - k(G) = 2^18, so the answer to Kourovka 20.52 is no (Jiao, computer-assisted)"
---
**Source.** *The first missing conjugate deficiency of an odd-order group*, research preprint, 28 November 2026, [`paper.tex`](https://github.com/MortisQAQ/kourovka-20-52/blob/cb70d4248019a0de08b628d72f3b44e0428b7733/paper.tex), the theorem in the introduction. The title page says: GPT-6.2 Astra led the investigation and proof, Gemini 4 Neon identified the problem, Haonan Jiao is the corresponding author.

**Status.** Reported. Not refereed and without a formal proof; the paper says so itself. The proof uses a computer: integer arithmetic reduces the possible orders of a non-nilpotent `G` to five, and each of the five is excluded by hand. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, does not mention the result and leaves the problem open.

A second check is reported by Ariel Ben Avi ([`NOTES.md`](https://github.com/arielbenavi/kourovka-20-52/blob/29d3cf3cce924cdb346df8b1b1e88a5eb23417f3/NOTES.md), Section 12, December 2026, with Claude): own programs and the library of small groups leave the same five orders, and the five arguments by hand were read without finding a gap. The README of the notes says: "This is not a peer review."

**What we checked** (16 December 2026). We read the statement, the exclusion of the five orders and the last section of the paper, and Section 12 of the notes. We did not run the programs and did not check the proof. There is therefore no route to this claim.

## Statement

`k(G)` is the number of conjugacy classes of `G`.

**Theorem (reported).** There is no finite group `G` of odd order with `|G| - k(G) = 2^18 = 16 · 16384`. For every `m` with `1 ≤ m < 16384` there is a finite non-abelian group `G` of odd order with `|G| - k(G) = 16m`.

For the second sentence the paper uses groups of A. Ferudun (preprint, October 2026, doi:10.5281/zenodo.23685552) for `m = 2^j` with `j ≤ 13`, and products with cyclic groups of odd order for the other `m`. The paper also describes groups with `|G| - k(G) = 2^38` and `2^68`.

## What it answers

Problem 20.52 (D. MacHale) asks whether for every `m > 0` there is a finite non-abelian group `G` of odd order with `|G| - k(G) = 16m`. If the theorem holds, the answer is no, and `m = 16384` is the least `m` without such a group.

The theorem says nothing about the multiples `16384 a` with `a > 1` odd. What is known with a Lean proof on the side of yes is in `odd-order-class-deficiency-many-values`; the two pages agree, since `16384 = 2^14` and 14 is neither odd nor of the form `3^r - 1`.
