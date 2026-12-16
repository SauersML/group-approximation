---
rg: 2
id: nilradical-kourovka-20-111
kind: claim
title: Some residually finite hereditarily just infinite group acts faithfully and self-similarly on the ternary tree and is not linear over any field (Kourovka 20.111, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-20-111/),
[Lean theorem `K20111.kourovka_20_111`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem20111/K20111/Theorem.lean#L14),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/20.111.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a group `G` with the following four properties.

1. `G` is residually finite.
2. `G` is infinite, and in every subgroup of finite index every nontrivial normal subgroup has finite index (hereditarily just infinite, for abstract subgroups).
3. `G` acts faithfully and self-similarly on the ternary rooted tree, transitively on the first level.
4. `G` has no faithful representation of finite degree over any field.

In the construction, not in the final statement: `G` is the group of all substitutions `(x + f, y + g)` over `F_3`, where `f`, `g` are power series in `x`, `y` without terms of degree less than two. This group is uncountable.

## The question

Kourovka Notebook 20.111, M. Vannacci, 2022: are there residually finite hereditarily just infinite groups with a self-similar action on a rooted tree that are not linear? **Answer: yes.** The question is answered as printed. It does not ask for finite generation, and the example is not finitely generated.

## The idea

Change coordinates by `B_a(x,y) = (x, xy + ax^2)`, one change for every letter `a ∈ F_3`. For every `A ∈ G` there are exactly one letter `b` and one `h ∈ G` with `A∘B_a = B_b∘h`. The rule "write `b` and go on with `h`" is the self-similar action. For just infiniteness, commutators and an averaging over translations produce, from any nontrivial element of a normal subgroup, elements with pure powers of `x` and of `y` as leading terms, and twelve commutators then give everything that is deep enough. A faithful matrix representation is impossible because the centralizers of finitely many elements keep getting smaller, while subspaces of matrices cannot.

## What it means for us

- **More than asked.** Point 2 holds for all normal subgroups and not only for closed ones. Their record says that points 2 and 4 follow from earlier work (Veronelli; Nikolov and Segal; Camina, Ershov) and that the tree action is the new part.
- **Our pages.** None on this group. Our pages on self-similar groups, for example `affine-self-similar-groups-are-function-field-linear`, are about affine maps, where the finitely generated groups turn out to be linear. This group shows what quadratic terms can do.
- **Next question.** None that we would take up.
