---
rg: 2
id: one-list-of-steps-leads-through-every-group
kind: claim
title: "There is one infinite list of steps that leads a blind walker through every group with d generators: in every group it has visited the whole ball B(n) after at most exp(C (log |B(n)|)^2) steps, with a constant C that depends only on d"
---

**The question.** A walker stands on the map of a group with `d` generators. It is blind: it does not know which group it is, it sees nothing and notices nothing. It only has a list, fixed once and for all: "first generator, second generator backwards, first generator, ...". *Is there one list that leads through all places, whatever the group is? And how long does it take?*

The first part is easy. Write down all words `u_1, u_2, u_3, ...` in the generators and their inverses, short ones first, and take the *easy list* `u_1 u_1^{-1} u_2 u_2^{-1} ...`. After each pair the walker is back at the start, and every place of every group is the end of some word. But this list is slow. If there are places at distance `n`, it needs at least `(2d)^{n-1}` steps to see all of them, also in the grid `Z^2`, where only about `2n^2` places are that near. A walker who knows the group needs at most twice as many steps as there are places in `B(n)`. What is the price for not knowing it?

**Theorem.** For every `d ≥ 1` there are a number `C` and an infinite list `w` of steps `s_1^{±1}, ..., s_d^{±1}` with the following properties. Let `G` be any group with `d` chosen generators, finite or infinite, and let `β(n)` be the number of places at distance at most `n` from the start. For every `n ≥ 1` the walker who follows `w` has visited all these places

1. after at most `exp(C (log β(n))^2)` steps;
2. after at most `C·β(R)^{186}` steps, where `R` is any radius with `B(R-1) ≠ B(R)` and `R > 9√d·n·log β(R)`.

The number `C` depends only on `d`, not on the group. Part 2 is better than part 1 if the group has few places in a ball that is a little larger than `B(n)`. For example: for every `D` there are numbers `H` and `C'`, which depend only on `d` and `D`, such that `(n+1)^{C'}` steps are enough if `β(R) ≤ R^D` for the single radius `R = ⌈H·n·log(n+1)⌉` (and `B(R-1) ≠ B(R)`).

So the walker is quick where there is little to see, although it does not know that.

**How much of this is new?** The point is that one constant serves all groups and all radii. If the constant may depend on the group, much is easy.

- If `β(n) ≥ q^n` with `q > 1`, the easy list needs at most a power of `β(n)` steps, with an exponent that depends on `d` and `q`. It also gives a bound as in part 1 as long as `log β(n) ≥ c√n`, with a constant that depends on `c`. This covers, for example, all residually nilpotent groups that are not of polynomial growth (Grigorchuk). Whether it covers all groups that are not of polynomial growth is Grigorchuk's gap conjecture.
- *Remark on countable families* (found by the second reader, checked by the author, not part of the theorem). For any countable family of groups, for example for all finitely presented groups, and so for all groups of polynomial growth, there is a list that needs at most `C_G·β(n)` steps in each group `G` of the family: go through the round trips of the known groups in turn. This list can be merged with `w` such that all these properties hold for one list (section 10 of the proof). So for a single group such as `Z^k` the price for not knowing it is only a constant factor.

**Why it is so.** *Take a list by chance.* A list of purely random steps does not work: in every infinite group that is not virtually `Z` or `Z^2` it misses places with probability 1 (Varopoulos). But one can start again and again: take a random word, walk it, walk it back, take the next one. How likely is it that a random word ends at a given place `x`? The number of steps is chosen such that two things are true.

- *A place nearby is nearly as likely as the start.* Let `B(n)` have `N` places. During the first steps, up to a constant times `n^2/log N` of them, the chance to be back at the start falls at most to a fixed power of `1/N`, and it falls more and more slowly. So at the end of this time it hardly changes from step to step, and then each place at distance at most `c·n/log N` is at least half as likely as the start, where `c` depends only on `d`.
- *It does not go far.* By the bound of Carne and Varopoulos it stays in the ball of radius `24n` during this time, except with a much smaller probability.

A constant times `log N` such pieces lead to any given place of `B(n)`, with a probability of at least `exp(-C(log N)^2)`. This gives the square of the logarithm. If the balls are small, one can use a radius that is larger by a factor `log n`, and then one piece is enough; this gives part 2. And because everything happens in a ball, only the map of this ball matters. There are not too many maps of this size. So a random collection of words that is not too long is good for all of them at the same time, and then there is a fixed collection that is good.

**For students.** The question, two easier theorems with proofs, a picture and exercises are on [a page of their own](../notes/new-branches/one-list-of-steps.md).

**What this does not say.** The list exists, and a computer can find it by trying (section 9 of the proof), but we have no simple description of it. We know no lower bound that is better than `β(n)` by more than a constant factor.

**Open.**

1. *Is a power always enough?* Let `d ≥ 2`. Is there a number `C`, which depends only on `d`, and a list that visits `B(n)` in every group after at most `C·β(n)^C` steps?
2. *Is the price ever a power?* Let `d ≥ 2`. Is there an `ε > 0` such that for every list there are groups `G` and radii `n` with `β(n)` as large as one likes for which it needs at least `β(n)^{1+ε}` steps? Here no single group that is fixed before the list will do, and no finite family of groups: for these there is a list with which the price is only a constant factor.

At least one of the two answers is yes. If the second one is no, then for `ε = 1` there is a list that needs fewer than `β(n)^2` steps as soon as `β(n)` is large; put a finite part of the easy list in front of it for the small balls, and the first answer is yes.

**Earlier work.** Lists of steps that lead through all finite connected graphs with `N` places and given degree are called *universal traversal sequences*. Aleliunas, Karp, Lipton, Lovász and Rackoff (FOCS 1979) showed with random walks that there are such lists with a length of at most a power of `N`; this is the model for our argument. In a finite graph the walker cannot get lost; in an infinite group it can, and this is the difficulty here. There is a large literature on explicit lists for finite graphs, for example Hoory and Wigderson (1993), Reingold (J. ACM 2008) and Ta-Shma and Zwick (2007). Lists that lead back to the start after each word are also well known (Disser and Klimm, 2023). Our proof uses the bound of Carne (1985) and Varopoulos (1985) and standard facts about random walks on groups. The idea for part 2 came from the first reader of this page, its present form and the remark on countable families from the second one. We found no earlier work on such lists for infinite groups (search of 2026-12-16; MathSciNet was not used, and most of the papers above were seen only as search excerpts).
