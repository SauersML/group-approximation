---
rg: 2
id: nilradical-kourovka-16-91
kind: claim
title: In the automorphism group of a free group of any infinite rank, the automorphisms trivial on the abelianization are the normal closure of a single one (Kourovka 16.91, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-16-91/),
[Lean theorem `IAG.kourovka_16_91`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1691/IAG/Notebook.lean#L62),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/16.91.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, a check by the Lean kernel, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

Let `F` be the free group on an infinite set `X`, and let `IA(F)` be the group of automorphisms that act trivially on `F/[F,F]`.

1. There is a `t ∈ IA(F)` whose normal closure in `Aut(F)` is `IA(F)`.
2. One can choose `t` such that for every `g ∈ IA(F)` there are permutations `p`, `q` of `X` with `g = (p t p^{-1}) (q t q^{-1})^{-1}`, where `p` and `q` also denote the automorphisms of `F` that they induce.

## The question

Kourovka Notebook 16.91, V. Tolstykh, 2006: is there an IA-automorphism of an infinitely generated free group `F` whose normal closure in `Aut(F)` is the group of all IA-automorphisms? **Answer: yes.** The question is answered as printed, for every infinite rank.

**Earlier work, by their record.** For finite rank the result goes back to J. Nielsen and W. Magnus; V. Tolstykh's survey ([arXiv:0807.4343](https://arxiv.org/abs/0807.4343), Question 9) records it and asks for infinite rank. The record names no partial answer for infinite rank. The other names stand for the method: generic automorphisms come from W. Hodges, I. Hodkinson, D. Lascar and S. Shelah, and for free groups of countable rank from R. M. Bryant and D. M. Evans ([doi](https://doi.org/10.1112/S0024610796004711)), there in the group of all automorphisms and not inside `IA(F)`.

## The idea

Look for an automorphism in `IA(F)` that is generic: every letter lies in a finite set of letters that generates an invariant subgroup, and every finite pattern of an IA-automorphism occurs on fresh letters, again and again. Two generic automorphisms are conjugate by a permutation of the basis; one builds the permutation piece by piece, back and forth. For a given `h` one then constructs, again in small steps, a `g` such that both `g` and `hg` are generic. So `h = (hg)g^{-1}` is a quotient of two conjugates of one fixed generic `t`. The care is in the finite pieces: a piece of an IA-automorphism has to be completed to an automorphism of a finite set of letters that is still trivial on the abelianization.

## What it means for us

- **More than asked:** two factors are enough, with permutations of the basis as the only conjugators.
- **Our pages:** none on free groups of infinite rank.
- **Next question:** none that we would take up.
