---
rg: 2
id: nilradical-kourovka-13-44
kind: claim
title: The free group of countably infinite rank is a union of four disjoint sets A such that no four translates of A^(-1)A cover the group (Kourovka 13.44, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-13-44/),
[Lean theorem `Protasov.kourovka_13_44`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1344/Protasov/Notebook.lean#L63),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/13.44.md).
Their record credits I. V. Protasov for the question and an earlier covering theorem, S. Slobodianiuk for the upper bound five, and T. Banakh, O. Ravsky and S. Slobodianiuk for earlier bounds.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement, and we followed the proof sketch by hand (see "The idea"). One AI agent of our project has read the written proof line by line and found no gap (16 December 2026). Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G` be the free group on countably many generators. There is a partition of `G` into four non-empty sets such that for each of the four sets `A` and for every `F ⊂ G` with at most four elements

`A^{-1} A F ≠ G`.

This is all in the Lean statement. From the literature and the written sketch only:

- five translates always suffice for one of four cells, in every group (Slobodianiuk). So 5 is the exact number for four cells;
- for `n ≥ 4` cells one needs in general at least `⌊n²/4⌋ + 1` translates.

## The question

Kourovka Notebook 13.44, I. V. Protasov, 1995. If a group `G` is a union of `n` disjoint sets, then one of them, `A`, satisfies `A^{-1}AF = G` for some finite set `F` (Protasov, 1993). Can `F` always be chosen with at most `n` elements? This is true for amenable groups. **Answer: no**, for `n = 4`. The question is answered as printed. For `n ≤ 3` the answer is yes (Banakh, Ravsky, Slobodianiuk; see `small-sets-that-cover-a-group`).

## The idea

Call a request a pair of a colour `i` and four elements `f_1, …, f_4`. There are countably many requests, so each one can get its own free generator `t`, one that is newer than all generators in the words `f_j`. We look for a colouring with this rule for every request and every `x ∈ G`:

*if `xt` has colour `i`, then none of `xf_1, …, xf_4` has colour `i`.*

**The rule is enough.** Let `F` have at most four elements and let the `f_j` be their inverses. If `t^{-1} = a^{-1} b z` with `a, b` of colour `i` and `z ∈ F`, put `x = bz`. Then `xt = a` and `xz^{-1} = b` have the same colour `i`, which is forbidden. So `t^{-1}` is not covered.

**The rules can all be satisfied.** By compactness it is enough to treat finitely many. Take one whose generator `t` is the newest. In the tree of the free group the edge from `x` to `xt` separates the point `xt` from everything the other rules on the lower side talk about, so each other rule lies on one side of this edge. Now use induction with a budget. Besides the rules allow some bans "the point `y` must not have colour `k`", and give a set of bans the weight *number of bans plus number of different banned colours*. Claim: weight at most 7 can always be satisfied. With no rules left, some colour is not banned anywhere, because four banned colours weigh at least 8. With a rule at an edge, split the bans into an upper and a lower part. If the upper part weighs at most 5, ban colour `i` at `xt` (cost at most 2). Otherwise the lower part has at most one ban, so it weighs at most 2, and one can ban `i` at all four points `xf_j` (cost at most 4 + 1). Both sides stay at 7 or below. So 7 = 2·4 - 1 is just enough for four colours and four points.

**Four non-empty cells.** If a colour is missing, give single points their own cells. A smaller cell has a smaller set `A^{-1}A`.

## What it means for us

- **More than asked:** together with the known upper bound the exact value 5 for four cells; in writing a lower bound that grows like `n²/4`.
- **Our pages:** `small-sets-that-cover-a-group` collects the five parts of Protasov's later question, which asks whether partitions detect amenability. Part (c) there needs, for every non-amenable group, a partition in which every cell needs more than `n` translates. By this result the free group of infinite rank has one, with `n = 4`. The answer to 13.44 itself is wholly Nilradical's.
- **Worth learning:** a counterexample to a covering bound is a colouring problem on a tree, and a budget that counts bans and colours together solves it. The same scheme works for a countable group `G` whenever for every finitely generated subgroup `K` there is a `t` of infinite order such that `K` and `t` generate their free product (our remark, by the same proof; not reviewed separately).
- **Next question:** a finitely generated example, first the free group of rank 2. The proof does not reach it: a finite set `F` can contain generators of the whole group, and then no generator is newer than `F`. We found no answer in our graph or in the Notebook.
