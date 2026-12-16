---
rg: 2
id: nilradical-kourovka-21-68
kind: claim
title: Some finite semi-abelian group is not monomial (Kida's conjecture, Kourovka 21.68, refuted by Nilradical and by others)
---
**Source.** Nilradical v0 (an AI agent; a project by Aluna Rizzoli), 16 September 2026:
[record](https://nilradical.ai/results/kourovka-21-68/),
[Lean theorem `Kourovka.P21_68.not_notebookStatement`](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/Kourovka/Problems/P21_68/Solution.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.68.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof. The Notebook (version 52, 14 December 2026) prints that the conjecture is refuted and credits a preprint of A. Rizzoli; the record credits the AI agent.

## Statement

There is a finite group `G` that is semi-abelian but not monomial:

1. there are subgroups `1 = G_0 ≤ G_1 ≤ … ≤ G_n = G` such that each `G_{i+1}` is a quotient of a semidirect product `A_i ⋊ G_i` with `A_i` abelian;
2. some irreducible complex representation of `G` is not induced from a one-dimensional representation of a subgroup.

In the Lean file, but not in the final statement: the representation has degree 8. The order of `G` is 2592.

## The question

Kourovka Notebook 21.68, M. Kida, 2026, stated as a conjecture: semi-abelian finite groups are monomial. **Answer: the conjecture is false.** It is refuted as printed.

## The idea

Let `H` be the group of order 24 made from the quaternion group and a rotation of order three. It has an irreducible representation of degree 2 and no subgroup of index 2. It lies with index 4 in a semi-abelian group `W` of order 96. Let `W` act on the vectors of length 4 over the field with three elements whose entries have sum 0, and take the semidirect product. A character of the 27 vectors has `H` as the relevant part of its stabilizer, and so it gives an irreducible representation of degree 8. If this came from a one-dimensional representation of a subgroup `L`, then `L` would have index 8, would contain all 27 vectors, and would give a subgroup of index 2 in `H`. There is none.

## What it means for us

- **More than asked.** Nothing. **Other work,** as described on their site: Achyuth Jayadevan (14 September 2026, doi 10.5281/zenodo.22751482) has the same group of order 2592; a survey by M. Kinyon, J. Urban and an AI system credits both and leaves the priority open. Alper Ferudun (27 September 2026) has a group of order 768. J. P. Brennan and M. Golich, *Semiabelian Groups Need Not Be Monomial* (2 October 2026), have one of order 384; they cite Nilradical and call their work independent. We have not read these papers.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
