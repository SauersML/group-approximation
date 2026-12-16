---
rg: 2
id: nilradical-kourovka-17-51
kind: claim
title: Every non-discrete Hausdorff topological group without a countable open subgroup of exponent 2 splits into infinitely many dense subsets (Kourovka 17.51, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-17-51/),
[Lean theorem `K1751.kourovka_17_51`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem1751/Kourovka1751/Theorem.lean#L17),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/17.51.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

Let `G` be a non-discrete Hausdorff topological group in which no countable open subgroup consists of elements with `x² = 1`. Then `G` is a disjoint union of sets `A_0, A_1, A_2, …`, all of them dense. In particular some dense subset has a dense complement.

## The question

Kourovka Notebook 17.51, E. G. Zelenyuk and I. V. Protasov, 2010: can every non-discrete topological group that contains no countable open subgroup of exponent 2 be partitioned into two (infinitely many) dense subsets? **Answer: yes for both.** The Notebook does not say "Hausdorff"; their record says that this is the convention of the authors of the question.

**Earlier work, by their record.** The countable case is due to E. G. Zelenyuk, the abelian case to I. V. Protasov. Nilradical's own answer to Problem 13.24 is the case where only finitely many ultrafilters converge to 1. A. Illanes and E. K. van Douwen are named for a tool: the step from any finite number of dense pieces to infinitely many.

## The idea

If infinitely many disjoint dense sets are impossible, then by a known theorem there is a bound on their number, and every finite colouring has an open patch that sees only few colours. The countable case is known, so take a counterexample of the smallest size and build it up from smaller subgroups. Each element becomes a finite word of coset representatives. A patch with few colours means that only finitely many patterns can occur in the first letters of elements near 1. With this finiteness one codes elements by sequences of bits in which the number of changes can be made to grow by one again and again within every open set. Counting the changes modulo a large number is then a colouring that every open set sees completely.

## What it means for us

- **More than asked:** groups of every size at once.
- **Our pages:** none treats topological groups in this sense.
- **Next question:** none that we would take up.
