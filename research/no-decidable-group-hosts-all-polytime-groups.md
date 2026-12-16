---
rg: 2
id: no-decidable-group-hosts-all-polytime-groups
kind: claim
title: "No group with solvable word problem contains all finitely generated groups whose word problem is solvable in polynomial time; it already misses a finitely presented solvable group of derived length at most three"
distinct_from:
  no-decidable-group-contains-every-polynomial-dehn-fp-group: "That excludes a host for the finitely presented groups with Dehn function at most a constant times n^18, whose word problems are in NP and are decided there in exponential time. Here the word problems are in P, with one exponent for all groups, and the groups are solvable of derived length at most three."
  polynomial-dehn-fp-groups-have-nonuniform-word-problem: "That builds a halting-indexed family by the embedding of Birget, Olshanskii, Rips and Sapir, with a polynomial Dehn function. This family comes from machine groups that are solvable, makes no statement on Dehn functions, and has word problems in P."
  fp-simple-envelopes-not-computable-from-presentations: "Its second part has inputs with word problem in P, but these are only the two groups F_2 and Z^2, which have a common host. It excludes computing a host, not the existence of one."
  complexity-bounded-host-classes-are-not-universal: "That bounds what a host with a bounded word problem can contain. Here the host may have any solvable word problem."
---

> **Gap found on 16 December 2026, repair in progress.** Step (3.2) of the proof uses a basis of the normal subgroup `T` that is not a basis: part 3 of `kms-group-with-stop-relations-simulates-all-words` is false as stated, and the algorithms of (3.3) give wrong answers for some words. A second, independent referee found this. The first review, with the verdict "correct", missed it. The referee proposes a repair that leaves the theorem and both corollaries as they are; until it is written and reviewed, please do not cite this page as proved.

**The question.** There is one finitely presented simple group that contains every hyperbolic group (`all-hyperbolic-groups-lie-in-one-fp-simple-group`; it rests on OpenAI's proof of the Boone--Higman conjecture). Is there one that contains every finitely generated group whose word problem is easy, that is, solvable in polynomial time? This was open problem 2 on the page `notes/new-branches/one-group-for-a-whole-class.md`. The answer is no.

**Theorem.** There are a number `d` and a program that turns every program `e` into a finite presentation of a group `G_e` and one of its generators, `w_e`, such that

1. `G_e` is solvable of derived length at most 3;
2. the word problem of `G_e` is solvable in time `O(n^d)`, where the constant depends on `e` and the exponent does not;
3. `w_e` is central, and `w_e = 1` in `G_e` if and only if `e` halts.

More precisely, one can write down two algorithms from `e`, both of which run in time `O(n^d)`. The first is correct for `G_e` if `e` halts, the second if `e` does not halt.

**Corollary 1.** No group with solvable word problem contains all groups `G_e`. In particular, no finitely presented simple group contains all finitely generated groups with word problem solvable in polynomial time, and these groups do not all occur in one decidable list, not even up to embedding.

A *decidable list* is a sequence of groups with one algorithm that solves the word problem in all of them, given the index.

**Corollary 2 (a group that is not in the host).** From an algorithm for the word problem of a finitely generated group `U` one can compute a program `e` that never halts and whose group `G_e` does not embed in `U`. So one gets a finite presentation of a solvable group and a correct polynomial-time algorithm for its word problem, and this group is missing in `U`. If `U` is a finitely presented simple group, a finite presentation of `U` is enough as input.

**What it means.** In each of these groups the only hidden information is one bit: whether a program halts, or in the language of the group, whether one central generator is trivial. Who knows the bit has a fast algorithm. But a group that contained all of them, and had any solvable word problem itself, would know all the bits.

All polynomial-time programs can be listed: take every program together with a clock `n^k + k`. So there is no obstacle on the level of sets of words. What cannot be listed, by Corollary 1, is which of these programs describe a group.

By OpenAI's proof of the Boone--Higman conjecture (`boone-higman-conjecture`) every single `G_e` lies in a finitely presented simple group. So the hosts exist one by one, and there is no common one.

**The idea.** The group `G_e` is the machine group of Kharlampovich, Myasnikov and Sapir for a machine that works in rounds. In round `s` it empties all its registers except the counter `s`, runs `e` from the beginning for `s` steps, and stops if `e` has halted. Otherwise it goes to round `s + 1`. The words of the group see every state of the machine, also states with nonsense in the registers. For most machines it is hard to say what becomes of such a state. Here the nonsense is gone after one round: after linearly many steps the machine has either stopped or is back on the one true run. So all full states that do not stop within this time are equal, and one bit says whether the true run stops.

**Limits.** The groups `G_e` for programs that do not halt cannot all be residually finite, since otherwise the halting problem would be solvable: for finitely presented residually finite groups one algorithm serves all of them (McKinsey). Whether the finitely presented residually finite groups with word problem in P have a common host is a different question, see the page named above.

**What was known.** Boone and Rogers (1966) proved that no single algorithm solves the word problem in all finitely presented groups with solvable word problem, and that no group with solvable word problem contains all of these groups is a classical consequence (Miller 1971; we know both statements from C. F. Miller's survey *Decision problems for groups*). For groups with word problem in NP the same was already in this repository (`no-decidable-group-contains-every-polynomial-dehn-fp-group`, and with smaller exponents `adian-rabin-exponent-ten`). Kharlampovich, Myasnikov and Sapir (arXiv:1204.6506v5, Lemma 4.13 and Theorem 4.18) have already used that a word of length `n` in their groups involves only polynomially many basis vectors, and they obtained finitely presented solvable groups with a huge Dehn function and a word problem in polynomial time. New here is only the choice of the machine and the conclusion for hosts.

Searched on 2026-12-16: this repository, and the web with the built-in search (six queries on universal groups for groups with word problem in polynomial time, on the uniform word problem of such groups, and on solvable groups; excerpts only), and the text of arXiv:2402.01882. There a group is called universal if its word problem is universal among computably enumerable equivalence relations, not if it contains other groups; the paper quotes the theorem of Boone and Rogers and has no time bounds. We found no earlier statement of the theorem or of Corollary 1.

**Who can use this.** Anyone who looks for one algorithm for a class of groups: it is not enough that each group in the class is easy, even with the same exponent for all of them and in the solvable world. For the Boone--Higman theorem it says that the construction of a host has to use more than a finite presentation and the exponent of the time bound, namely information from which an algorithm for the word problem can be computed (last paragraph of the proof page).
