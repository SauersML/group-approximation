---
rg: 2
id: nilradical-kourovka-20-85
kind: claim
title: The only tame almost primitive elements of free groups are products of commutators or of squares over a basis (Kourovka 20.85, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-20-85/),
[Lean theorem `K2085.classification`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem2085/K2085.lean#L61),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/20.85.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `F` be a free group of finite rank at least two and let `g ∈ F` not be primitive. Suppose that for every subgroup `H` of `F` and the least `n ≥ 1` with `g^n ∈ H`, if there is one, either `g^n` is primitive in `H` or `[F:H] = n`. Then `F` has a basis such that `g` is

- a product `[a_1,b_1]⋯[a_g,b_g]`, or
- a product `c_1^2⋯c_p^2`,

in which each basis element occurs in exactly one factor. In the written sketch only: the converse, which was known.

## The question

Kourovka Notebook 20.85, G. Rosenberger and L. Wienke, 2022: are there tame almost primitive elements other than these two families and their products `uv`? **Answer: no.** A mixed product `uv` is a product of squares in another basis. The answer uses the convention of the authors' book that `g` itself is not primitive. Read literally, the condition printed in the Notebook also holds for every primitive element.

## The idea

Take a shortest word for `g` up to automorphisms and draw the graph of its turns (the Whitehead graph). Suppose that some letter occurs at least three times. Then one can build a finite covering of the rose in which repeated reading of `g` gives one long closed path that visits every sheet but misses some turn. This gives a subgroup `H` in which the first returning power `g^n` has `n < [F:H]`, and the shape of the turn graph shows that `g^n` is not part of a basis of `H`. So every letter occurs exactly twice, and such words have been classified for a long time: they are the words of closed surfaces.

## What it means for us

- **More than asked.** Nothing in the statement. The answer is a complete list up to a change of basis, and the mixed products `uv` are not a third family.
- **Our pages.** None about almost primitive elements.
- **Next question.** None that we would take up.
