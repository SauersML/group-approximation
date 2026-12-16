---
rg: 2
id: nilradical-kourovka-21-79
kind: claim
title: In some nontrivial finitely generated left-orderable group every element is distorted (Kourovka 21.79, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-79/),
[Lean theorem `K2179.answer`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem2179/K2179/Theorem.lean#L16),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/21.79.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There are a nontrivial group `G` with a total order invariant under multiplication from the left and a finite generating set of `G` such that, for the word length `L` of this generating set and every `g ∈ G`, `L(g^n)/n → 0` as `n → ∞`.

## The question

Kourovka Notebook 21.79, Y. Lodha and A. Navas, 2026: do there exist finitely generated left-orderable groups in which every nontrivial element is distorted? The Notebook remarks that countable groups with this property are easy to make. **Answer: yes.** The question is answered as printed. It also follows from their later answer to 21.80 (`nilradical-kourovka-21-80`).

## The idea

To distort `g` it is enough to find, for each `k`, one power `g^N` that a word of length less than `N/k` can express. Fix a finite alphabet of increasing maps of the line that may still be changed. For each word `g` there is a bound `C`, and after that, for each `N`, a change of the maps that makes `g^N` equal to a word of length at most `C`. The line is labelled by a recurring pattern, so a point moved by all powers of `g` still meets only one of two reserved regions. One region stores the pieces of `g^N`, the other stores the way to reach them, and a commutator reads a stored map. A limit over all pairs of a word and a number `k` gives the group.

## What it means for us

- **More than asked.** One finite generating set serves all elements. The later answer to 21.80 gives the strongest possible form: there every element is conjugate to its square, so `L(g^n)` is at most a constant times `log n`, and no element of infinite order can do better for all `n`, because balls grow at most exponentially.
- **Our pages.** None on this question. `osin-torsion-free-two-conjugacy-class-groups-exist` gives finitely generated torsion-free groups in which every element is distorted, without an order.
- **Next question.** Is there a finitely presented left-orderable group in which every element is distorted?
