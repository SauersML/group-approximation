---
rg: 2
id: kourovka-21-29-rizzoli-thomas
kind: claim
title: In some finite primitive permutation group with a regular suborbit two points have no common partner with trivial two-point stabilizers (Kourovka 21.29, answered by Rizzoli and Thomas)
---
**Source.** Aluna Rizzoli and Adam R. Thomas, *Common neighbour conjectures for Saxl graphs fail at every base size*, [arXiv:2609.01367](https://arxiv.org/abs/2609.01367), September 2026. A Lean proof of one of their counterexamples is in the repository of the Nilradical project:
[Lean theorem `Kourovka.P21_29.not_notebookStatement`](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problems/P21_29/Solution.lean),
[problem page](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problems/P21_29/README.md). The project says that this is a result of Rizzoli and Thomas and not of its AI agent, so please cite the paper.

**Status.** Preprint, and a Lean proof of one example recorded in the repository, not run by us. We read the final Lean statement and compared it with the statement below. We did not read the preprint. The Notebook (version 52, 14 December 2026) prints this answer and credits the two authors.

## Statement

There are a finite primitive group `G` of permutations of a set `Ω` in which some two points have trivial common stabilizer, and two points `α`, `β` such that for every `γ ∈ Ω` at least one of the groups `G_{α,γ}` and `G_{β,γ}` is not trivial.

In the construction, not in the final statement: `Ω` is the space of dimension 9 over the field with three elements, so it has `3^9 = 19683` points. `G` consists of the translations and a linear group of order 1152.

## The question

Kourovka Notebook 21.29, T. C. Burness and M. Giudici, 2026: let `G` be a finite primitive permutation group with a regular suborbit. Is there for all `α`, `β` a `γ` such that `G_{α,γ}` and `G_{β,γ}` are both trivial? Joining two points when their common stabilizer is trivial gives the Saxl graph of `G`; the question is whether any two points have a common neighbour in it. **Answer: no.** The question is answered as printed.

## The idea

The linear group is made of sign changes of the nine coordinates, with product 1 on each of three triples of places, and of the rotations and reflections of the nine places. It acts irreducibly, so the affine group is primitive. Because of the translations, `α` and `γ` have trivial common stabilizer exactly when only the identity of the linear group fixes the vector `γ − α`. One vector with this property is written down. For the vector `β = (0,1,1,0,1,1,0,1,1)` and every `γ`, some element different from 1 fixes `γ` or `γ − β`. Lean checks this for all 19683 vectors with a list of such elements.

## What it means for us

- **More than asked.** By the title of the preprint, the related conjectures for larger base size fail as well. This is not part of the Lean proof.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
