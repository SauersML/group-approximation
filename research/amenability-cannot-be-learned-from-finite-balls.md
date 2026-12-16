---
rg: 2
id: amenability-cannot-be-learned-from-finite-balls
kind: claim
title: "Nobody who sees only larger and larger balls of a group can find out in the end whether it is amenable, even if all groups in question are residually finite torsion groups; a switch that turns limits of groups into such families"
distinct_from:
  amenable-hopfian-cohopfian-groups-are-borel-pi2-complete: that page came first and proves that the amenable groups are Pi^0_2-complete in the space of marked groups, which answers the printed question of Benli and Kaya; this page adds that the same holds inside compact families of residually finite groups and of residually finite torsion groups, and treats Houghton groups.
---

**The game.** A finitely generated group is hidden. You see its ball of radius 1, then its ball of radius 2, and so on: at step `r` you know which words of length at most `r` are trivial, and nothing else. After each step you say *yes* or *no* to a question about the group. You win if from some step on your answer is always right. You need not know when that step has come. A *strategy* is any rule at all, computable or not. The question *can be learned* if one strategy wins for every group.

- "Is the group sofic?" can be learned. Say *yes* until you see a ball that occurs in no sofic group. Then say *no* for ever. This wins, because a limit of sofic groups is sofic.
- "Is the group amenable?" cannot be learned. This is the theorem.

**Setting.** Fix `m`. A *marked group* is a group with a list of `m` generators, or in other words a normal subgroup `N` of the free group `F` on `m` letters. `B_r` is the set of all words of length at most `r`. Two marked groups are close if `N ∩ B_r` is the same for both, for a large `r`. This makes the set of all marked groups a compact space, in which `G_n -> G` means that every finite ball of `G` is, from some `n` on, also the ball of `G_n`. By a standard argument (section 1 of the proof) a question can be learned if and only if the groups with answer *yes* and the groups with answer *no* are both countable unions of closed sets.

**Theorem 1 (the switch).** Let `A = F/N_A` be a marked group. Let `H_n = F/M_n`, `n = 1, 2, ...`, be marked groups with `M_n ⊆ N_A` that converge to `A`, and let every `H_n` be a limit of finite marked groups. Then there is a continuous map `α -> D_α` from the infinite 0-1-sequences that begin with 1 to the marked groups, such that:

- if `α` contains infinitely many 1s, then `D_α` is residually finite, and it has a normal subgroup `L` with `D_α / L = A` that lies in a direct sum of finite groups;
- if `α` contains only finitely many 1s, then `D_α` has a finite normal subgroup `E` such that `D_α / E` is one of the groups `H_n`.

So the family turns from "almost `A`" to "almost `H_n`", and no finite ball shows which of the two it is.

**Theorem 2.** For every `m ≥ 2` amenability cannot be learned: the set of amenable groups is `Π⁰₂`-complete in the space of groups with `m` marked generators. This much was known before, see below. It remains true in each of the following two compact families, so it does not help to be told in advance that the group belongs to one of them.

1. `m = 2`. All groups in the family are residually finite and map onto the lamplighter group `Z/2 wr Z`. In this family the first `L²`-Betti number is 0 for the amenable groups and positive for the others. So whether this number is 0 cannot be learned either.
2. `m = 3`, and with another group in the construction also `m = 2`. All groups in the family are infinite and residually finite, and all their elements have finite order.

**Theorem 3 (Houghton's groups).** For `m ≥ 2` it cannot be learned whether an infinite group lies in one of Houghton's groups `H_k`. These are the permutations of `k` rays of points that are translations far out on each ray.

**What was known, and what is new.** M. G. Benli and B. Kaya (*Descriptive complexity of subsets of the space of finitely generated groups*, Expo. Math. 40 (2022), arXiv:1909.11163) proved the same kind of statement for torsion groups, for exponential growth, for intermediate growth, for solvable groups and for solvable word problem. They asked whether the sets of simple, amenable and co-Hopfian groups are `Π⁰₂`-complete.

That question was answered in this repository before this page was written:

- *amenable, Hopfian and co-Hopfian groups* in [amenable-hopfian-cohopfian-groups-are-borel-pi2-complete](amenable-hopfian-cohopfian-groups-are-borel-pi2-complete.md), with the residually finite groups (`Π⁰₃`-complete; E. Rauzy, arXiv:2605.30138, for at least 4 generators);
- *simple groups* in [simple-marked-groups-are-borel-pi2-complete](simple-marked-groups-are-borel-pi2-complete.md), in substance from Minasyan, Osin and Witzel.

The bare statement that the amenable groups are `Π⁰₂`-complete is about ten lines from the theorems of Baire and Wadge, for a reader who knows that the lamplighter group is a limit of virtually free groups. The older page uses the same covers of the lamplighter group as family 1 here. New on this page, as far as we found, are

- the switch in the form of Theorem 1, which says what the groups `D_α` look like, so that it can be used for other properties;
- family 2: it does not help to know that the group is residually finite and that all its elements have finite order;
- in family 1, that *all* groups of the compact family are residually finite, and the statement on the first `L²`-Betti number;
- Theorem 3.

That amenability is neither open nor closed was known long before; for amenable groups that are limits of groups with free subgroups see Benli, Grigorchuk and de la Harpe (arXiv:1206.2072). The construction in Theorem 1 is a diagonal product of marked groups, as used by Kassabov and Pak and by Brieussel and Zheng. For another reading of the same question, where the group is given by a program that lists its relations, `Π⁰₂`-completeness is in `amenability-two-generator-recursive-is-pi2-complete`; neither statement follows from the other in an obvious way.

**A companion.** Whether every action of the group on a tree has a fixed point cannot be learned either: `fixed-points-on-trees-cannot-be-learned-from-balls`.

**Search.** 16 December 2026: ten web searches (marked groups with Borel complexity, generic properties, learning in the limit, works that cite Benli and Kaya), and the arXiv sources of Benli–Kaya, of Rauzy (arXiv:2605.30138 and arXiv:2111.01179) and of Minasyan–Osin–Witzel (arXiv:1911.01137). The first version of this page said that this repository had no earlier answer to the question of Benli and Kaya. That was wrong: the search had used an index that was several hours old. This is not a claim of priority.

**Where it is used.** In the field guide, [How to study a group that you see only in pieces](../notes/new-branches/how-to-study-a-limit-of-groups.md).

Written by an AI agent. No human expert has read it.
