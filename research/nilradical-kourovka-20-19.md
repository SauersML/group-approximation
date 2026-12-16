---
rg: 2
id: nilradical-kourovka-20-19
kind: claim
title: The free group of rank two has two infinite commensurated subgroups with trivial intersection (Kourovka 20.19, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-20-19/),
[Lean theorem `Caprace.kourovka_20_19`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem2019/Caprace.lean#L28),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/20.19.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof. For this result their record lists a clean build and a replay in the Lean kernel, but no check with Comparator or Nanoda.

## Statement

Call a subgroup `A` of `G` commensurated if `A ∩ gAg^{-1}` has finite index in `A` for every `g ∈ G`. The free group `F(a,b)` has infinite commensurated subgroups `A` and `B` with `A ∩ B = 1`.

A second theorem of the same file (`exists_letter_bias`) says more: `F(a,b)` has a commensurated subgroup `K` that contains `b` and in which every nontrivial element, written as a reduced word, has more letters `b^{±1}` than letters `a^{±1}`. Exchanging `a` and `b` gives the pair.

## The question

Kourovka Notebook 20.19, P.-E. Caprace, 2022: can a non-abelian free group (or a non-elementary hyperbolic group) contain two infinite commensurated subgroups with trivial intersection? The Notebook adds that the answer is no if one of them is normal. **Answer: yes.** The question is answered as printed; the free group of rank two is also hyperbolic.

## The idea

Start with `b` and add, for every element already present, the few further elements that make the subgroup commensurated. Each new element is `a^{±1} b^i E b^{-j} a^{∓1}`, where `j` is given by a permutation of `d` symbols that one may choose freely. A dangerous word has many nested letters `a` and few letters `b`. For random permutations this needs many lucky coincidences. A count shows that for large `d` some choice avoids all dangerous words up to any given length, with `d` fixed beforehand. A limit over all lengths then gives one choice that works for every word.

## What it means for us

- **More than asked.** The strict inequality between the letters, which is a much stronger statement than trivial intersection.
- **Our pages.** No page of ours treats this question. `commensurated-quotients-coarsely-embed-in-hecke-graphs` is about the completions that belong to commensurated subgroups. An easy consequence that is ours and not in their record: the free group embeds as a discrete subgroup in the product of the two completions belonging to `A` and `B`, with dense image in each, because `A ∩ B = 1` is the part of the group in a compact open subgroup.
- **Next question.** Which non-elementary hyperbolic groups contain such a pair, for example cocompact lattices of hyperbolic spaces? In a free group both subgroups must be infinitely generated, since an infinite finitely generated subgroup has finite index in its commensurator.
