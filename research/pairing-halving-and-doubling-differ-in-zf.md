---
rg: 2
id: pairing-halving-and-doubling-differ-in-zf
kind: claim
title: "Reported: without choice, three meanings of 'every infinite set is even' differ: it is consistent that every infinite set splits into pairs but not every one into two equal halves, and that every one has two equal halves but not every one is as large as its double (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Pairing, halving and doubling infinite sets in ZF](https://github.com/elliotglazer/astra-6-3-math/tree/evenness-v1.0.0/evenness)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `evenness-v1.0.0`, 12 December 2026, 44 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean in this project; for point 2 see the other proof below.

**What we checked** (16 December 2026). We read the introduction, the theorems with their definitions and the release record at the tag, and both questions with their comments. We did not check the proof.

**The questions.** Point 1: Joel David Hamkins, [MathOverflow 69461](https://mathoverflow.net/questions/69461), 4 July 2011. Point 2: jiahui, [MathOverflow 516973](https://mathoverflow.net/questions/516973), 18 November 2026.

**Another proof of point 2.** The MathOverflow user random1463 made one public a few hours earlier on 12 December 2026, also found with GPT-6.3 Astra, with a different construction and with a Lean proof: [halving-and-doubling-in-zf](https://github.com/Justanavidreader/halving-and-doubling-in-zf). The author of the question writes there that the Lean code compiled and that they checked the statements. We have not looked at that code.

## Statement

For every infinite set `X`, without the axiom of choice, one can ask for

- *pairing*: `X` has a partition into sets with two elements;
- *halving*: `X` is the union of two disjoint sets with a bijection between them;
- *doubling*: there is a bijection between `X` and two disjoint copies of `X`.

In `ZF`, doubling for all infinite sets gives halving for all, and that gives pairing for all. If `ZF` is consistent, then so are

1. `ZF`, dependent choice, pairing for every infinite set, and an infinite set that cannot be halved;
2. `ZF`, halving for every infinite set, and an infinite set that cannot be doubled.

So neither implication can be reversed. In the model for point 2 the reals can be well-ordered and countable choice fails.

## Where groups come in

The model for point 2 rests on a theorem about groups (Theorem 7.1 of the paper): in a suitable forcing extension there is for every `h` a descending tower `H_0 ≥ H_1 ≥ … ≥ H_h` of locally finite 2-groups, each contained in the commutator subgroup of the one before. Whenever the group at one level acts on a set, every nontrivial orbit type of the group at the next level that occurs finitely often occurs an even number of times; the same holds for direct sums of such towers. Yet some set with an action of `H_0` has a nontrivial orbit type of `H_h` that occurs at least once and at most `2^h` times. The first fact lets one halve every set, the second forbids doubling one of them.
