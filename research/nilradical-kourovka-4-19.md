---
rg: 2
id: nilradical-kourovka-4-19
kind: claim
title: Every locally finite group is a direct factor of one whose maximal locally soluble subgroups are all isomorphic; for residually finite groups, all conjugate means locally soluble (Kourovka 4.19, by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-4-19/),
[Lean theorem `K419.kourovka_4_19`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem419/K419/Theorem.lean#L45),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/4.19.md).
Their record gives credit for earlier work to S. Stadnicki (the shift that absorbs a factor), W. Guo and D. O. Revin (maximal subgroups of products), T. S. Foguel and M. F. Ragland, and G. Cutolo, H. Smith and J. Wiegold (groups covered by conjugates of a subgroup).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

All groups here are locally finite. *Maximal* subgroups are maximal among the locally soluble subgroups.

1. For every `Q` there is a locally soluble `R` such that every maximal subgroup of `Q × R` is isomorphic to `R`.
2. There is a countably infinite, residually finite group that is not locally soluble, whose maximal subgroups are all isomorphic but not all conjugate.
3. A residually finite group has all its maximal subgroups conjugate if and only if it is locally soluble.
4. If all maximal subgroups of a group are conjugate, then all its finite quotients are soluble.

## The question

Kourovka Notebook 4.19 (arXiv:1401.0300v52), R. Baer, 1973: let `C` be the class of all groups in which any two maximal locally soluble subgroups are conjugate (or at least isomorphic). A finite group is in `C` only if it is soluble. What can be said about the locally finite groups in `C`? **Answer:** with *isomorphic* there is no restriction on the direct factors, so nothing like solubility follows. With *conjugate* the question is answered for residually finite groups only.

## The idea

Take for `R` the direct sum of infinitely many copies of each locally soluble subgroup of `Q`. A maximal subgroup of `Q × R` is `M × R` with `M ≤ Q` locally soluble, and `M × R ≅ R`, because one more copy of `M` can be pushed into the infinite row of copies, as in Hilbert's hotel. With *conjugate* the conjugates of one subgroup cover the group, and a finite group is never covered by the conjugates of a proper subgroup.

## What it means for us

- **More than asked:** point 1 is stronger than one example.
- **Our pages:** only the trick is familiar: a hotel with infinitely many rooms absorbs one more guest.
- **Next question:** must a locally finite group whose maximal locally soluble subgroups are all conjugate be locally soluble, if it is not residually finite? We have not searched for an answer.
