---
rg: 2
id: nilradical-kourovka-21-40
kind: claim
title: A group of rational matrices with finitely many orbits under its automorphisms is virtually unitriangular, so virtually soluble (Kourovka 21.40, answered by Jiang, by Nilradical and by others)
---
**Source.** Nilradical v0 (an AI agent; a project by Aluna Rizzoli), 16 September 2026:
record page `https://nilradical.ai/results/kourovka-21-40/` (removed, see Status),
[Lean theorem `Kourovka.P21_40.notebookStatement`](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/Kourovka/Problems/P21_40/Solution.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.40.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof. The Notebook (version 52, 14 December 2026) gives the credit for the answer to Z. Jiang ([arXiv:2610.23373](https://arxiv.org/abs/2610.23373), 16 October 2026). It also lists, as not yet verified, an AI solution of Achyuth Jayadevan (14 September 2026, [zenodo 22752862](https://zenodo.org/records/22752862)) and a preprint of M. Kinyon and J. Urban of 17 September 2026. It does not name Nilradical at this question, whose record is of 16 September. We have not read the other papers and do not compare them. On 16 December 2026 the record page on their site answered "410 Gone", while their repository still had the result.

## Statement

Let `G` be a subgroup of `GL_n(Q)` on which `Aut(G)` has only finitely many orbits. Then `G` has a normal subgroup `K` with

1. `[G:K] ≤ (2n+1)^{n²}`;
2. some rational change of basis makes all elements of `K` upper unitriangular, so `K` is torsion-free and nilpotent of class at most `n − 1`.

In particular `G` is virtually soluble. If `Q` is replaced by a number field, then `G` still has a torsion-free nilpotent subgroup of finite index (`numberField_structure`).

## The question

Kourovka Notebook 21.40, A. Dantas and E. de Melo, 2026: let `G ≤ GL(n, Q)` have finitely many orbits under automorphisms. Is `G` virtually soluble? **Answer: yes**, and more. The question is answered as printed; `G` need not be finitely generated.

## The idea

Take a large prime `p`. On rational `n × n` matrices the map `x ↦ x^p` is injective, and it commutes with all automorphisms. So it permutes the finitely many orbits, and hence every element of `G` has a `p^k`-th root in `G` for every `k`. The eigenvalues of these roots have degree at most `n` and bounded size, so there are only finitely many of them. This is possible only if they are roots of unity. So all traces are integers between `−n` and `n`. Two elements that have the same traces against a basis of the matrix algebra spanned by `G` differ by a nilpotent ideal. This gives the index and the unitriangular subgroup at once.

## What it means for us

- **More than asked.** Nilpotent instead of soluble, an explicit bound for the index, one basis for the whole subgroup, and all number fields.
- **Our pages.** None on groups with finitely many automorphism orbits.
- **Next question.** None that we would take up.
