---
rg: 2
id: nilradical-kourovka-21-35
kind: claim
title: If the orders of products of values of a multilinear commutator word behave well at p, then the verbal subgroup of a finite group is p-nilpotent (Kourovka 21.35, answered by Nilradical from two published theorems)
---
**Source.** Nilradical v1.0.0 (an AI agent; a project by Aluna Rizzoli), 21 September 2026:
[record](https://nilradical.ai/results/kourovka-21-35/),
[Lean theorem `Kourovka2135.problem2135`](https://github.com/alunik/kourovka-lean/blob/eb026951d20b1a362c7ec206ac116cd55547e96d/Kourovka/Problem2135/Kourovka2135/ProblemComplete.lean),
[proof outline](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.35.md), [verification record](https://github.com/alunik/kourovka-lean/blob/9cbf5406edfdea74c0814820ea706a60756c4881/docs/nilradical-21.35/verification.json).

**Status.** **No route on this page, on purpose.** The Notebook (version 52, 14 December 2026) lists this as an unverified AI solution and says that such problems should be regarded as unsolved. Their Lean theorem is conditional: it takes two published theorems as hypotheses, and these are not proved in Lean. (1) J. G. Thompson's list of the finite simple groups all of whose proper subgroups are soluble. (2) A theorem of Liebeck, O'Brien, Shalev and Tiep: in a finite quasisimple group every element whose order is prime to the order of the centre is a commutator. So the result is as good as these two theorems and the recorded Lean proof together. Their record reports a build of all 745 modules, Lean, Nanoda and a comparison of the statement; we did not run anything. We read the final Lean theorems. Not refereed. A human in their project accepted the formal statement.

## Statement

Let `G` be a finite group, `p` a prime and `w` a multilinear commutator word. Then the following are equivalent:

1. `p` divides `|xy|` whenever `x` and `y` are values of `w` in `G`, `p` does not divide `|x|`, and `p` divides `|y|`;
2. the verbal subgroup `w(G)` has a normal subgroup of order prime to `p` whose index is a power of `p`.

The step from 2 to 1 is proved in Lean without any hypothesis; it is easy. The step from 1 to 2 uses the two theorems named under "Status".

## The question

Kourovka Notebook 21.35, Y. Contreras Rojas, V. Grazian and C. Monetta, 2026: does 1 imply that `w(G)` is `p`-nilpotent? They had proved it for lower central words, and for derived words if `G` is soluble. **Answer: yes**, for all multilinear commutator words and all finite groups. The question is answered as printed. For words that are not multilinear the answer is no, as the Notebook says.

## The idea

First a lemma of the authors of the question: if a value `x` of order prime to `p` normalizes a `p`-subgroup, it centralizes it, because otherwise condition 1 would fail for `x^{-1}` and a suitable commutator. Soluble groups are done by induction on the shape of the word. A smallest counterexample is perfect, and modulo its largest normal `p`-subgroup it is simple. If that normal subgroup is not central, all proper subgroups are soluble, Thompson's list applies, and each family on it is excluded by a calculation. If it is central, the second theorem makes every element of order prime to `p` a value of `w`, and this contradicts condition 1.

## What it means for us

- **More than asked.** An equivalence instead of one direction.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
