---
rg: 2
id: nilradical-kourovka-13-24
kind: claim
title: A non-discrete Hausdorff group with only finitely many ultrafilters converging to 1 has a countable open subgroup of exponent 2 (Kourovka 13.24, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-13-24/),
[Lean theorem `K1324.kourovka_13_24`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1324/Kourovka1324/Theorem.lean#L20),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/13.24.md).
Their record credits E. G. Zelenyuk for the question, the countable and abelian cases, and the ideas of colouring supports and coding by words.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G` be a Hausdorff topological group that is not discrete. Suppose that only finitely many ultrafilters on `G` converge to 1. Then `G` has an open subgroup `H` that is countably infinite and satisfies `x² = 1` for all `x ∈ H`.

## The question

Kourovka Notebook 13.24, E. G. Zelenyuk, 1995. Zelenyuk had proved it for countable `G` (1997). **Answer: yes**, for all Hausdorff groups. The Notebook does not say "Hausdorff"; the header of the Lean file says that Zelenyuk's paper of 1997 does. The condition is needed: their record gives the group of order 3 with the indiscrete topology as a counterexample without it.

## The idea

- If `k` ultrafilters converge to 1 and `G` is coloured with finitely many colours, at most `k` colours occur in every neighbourhood of 1. So a colouring with more recurring colours is a contradiction.
- Suppose elements can be coded by words of zeros and ones such that the code of `xy` is the code of `x` followed by the code of `y` for `y` close to 1, inversion exchanges 0 and 1, and the empty word belongs to the elements with `x² = 1`. Colour a word by the number of its changes between 0 and 1, modulo `k + 1`. Products of small elements and their inverses realise every colour near 1. So near 1 only empty words occur, that is, `x² = 1` there.
- Making such a code for uncountable groups is the hard part. It uses an induction on the cardinality.
- A group with `x² = 1` is a vector space over the field with two elements. A second colouring, by the size of the support, shows that a neighbourhood of 1 is countable.

## What it means for us

- **More than asked:** nothing beyond the question.
- **A second question falls.** Problem 13.25 (also Zelenyuk) asks whether the semigroup `τ(G)` of all ultrafilters converging to 1 consists of idempotents whenever it is finite. For countable `G` this is a theorem of Zelenyuk (Mat. Studii 14 (2000); quoted from the Notebook, not read by us). For Hausdorff `G` the general case follows: if `G` is discrete, there is only the principal ultrafilter. If not, take the open subgroup `H` from above. Every ultrafilter converging to 1 contains `H`, so `τ(G) = τ(H)`, and `H` is countable. This is our remark. The record of Nilradical does not mention it, and the edition of the Notebook that we read (arXiv:1401.0300v52) lists 13.25 as open.
- **Our pages:** none is touched.
- **Next question:** none that we would follow.
