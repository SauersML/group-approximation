---
rg: 2
id: nilradical-kourovka-9-44
kind: claim
title: In a Hausdorff group all power maps pull compact sets back to compact sets iff well separated finite sets A have a large product set AA (Kourovka 9.44, a criterion by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-9-44/),
[Lean theorem `K944.kourovka_9_44`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem944/K944/Theorem.lean#L210),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/9.44.md).
Their record credits V. M. Poletskikh for the question, the nilpotent case and a soluble example, V. S. Charin and V. M. Poletskikh for the definition, and M. Bonatto, D. Dikranjan and D. Toller for the discrete case with finite fibres.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement, and we followed the proof sketch by hand. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

For a subset `K` of a group call a set `K`-*separated* if `ab^{-1} ∉ K` for any two different members `a, b`. For a Hausdorff topological group `G` the following are equivalent:

1. for every `n ≥ 1` and every compact `C ⊂ G` the set `{x : x^n ∈ C}` is compact;
2. for every `r ≥ 2` and every compact `K` there is a compact `L` such that for every `L`-separated set `A` with `r` elements and `1 ∈ A` the set `AA` contains `r + 1` elements that are `K`-separated.

## The question

Kourovka Notebook 9.44, V. M. Poletskikh, 1984: *describe* the locally compact locally soluble groups with property 1 ("layer compact"). The answer is a criterion that holds for all Hausdorff groups. Whether it counts as the description that was asked for is a matter of taste: it does not list groups, and to use it one has to check a condition on product sets for each `r` and `K`. For discrete groups "compact" means "finite".

## The idea

If 2 fails for some `r` and `K`, a separated set `A` has `Ax` inside few translates of a compact set for every `x ∈ A`. Then the powers `1, x, …, x^r` lie in `r` translates of one compact set, so two of them are close, and a small power of `x` lies in a compact set that depends only on `r` and `K`. By 1 so does `x`. Conversely, if `x^n ∈ C` but no smaller power is near 1, the set `A = {1, x, …, x^{n-1}}` is separated, while `AA` lies in `A ∪ CA`. That is too small for 2.

## What it means for us

- **More than asked:** no local compactness and no solubility is needed.
- **Our pages:** none is touched.
- **Next question:** for discrete groups property 1 says that each element has only finitely many `n`-th roots for each `n`. We see no use of the criterion for our questions yet.
