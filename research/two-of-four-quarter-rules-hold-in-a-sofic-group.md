---
rg: 2
id: two-of-four-quarter-rules-hold-in-a-sofic-group
kind: claim
title: Any two of the four quarter rules for swaps of six squares and their halves hold in a nontrivial sofic group, while all four force Brin's group 2V
distinct_from:
  swaps-of-halves-that-determine-brin-2v: that says what all four rules force. This says that two of them, also two neighbouring ones, force nothing of the kind.
  thompson-v-is-sofic: that covers the two pairs of opposite quarters. This covers neighbouring quarters, where one of the two directions acts with infinitely many pieces.
  subexponential-activity-rn-groups-are-sofic: that has the pointer states and the stopping marks used here, for groups of tree automorphisms. Here the marks decide where a cut in the second direction ends.
artifacts:
  - research/artifacts/two_neighbouring_quarters.py
  - research/artifacts/three_quarter_rules_with_a_twist.py
---
**In plain words.** Take six squares and the swaps of two disjoint pieces, where a piece is a square or half of one. A quarter can be cut out of a square in two ways: first left or right, then bottom or top, or the other way round. If both ways agree for all four quarters, no finite system can imitate the swaps. *How many quarters may agree before this happens?* At least two, and it does not matter which two: permutations of finite sets can then obey all rules as closely as we like, while every swap moves nearly every point.

**Setting.** Notation as in `swaps-of-halves-that-determine-brin-2v`: six cells, their halves `iL, iR` and `iB, iT`, and elements `[a b] = [b a]` of a group for disjoint cells or halves `a, b`, with the rules (R1) squares are 1, (R2) swaps move swaps, (R3) `[i j] = [iL jL][iR jR] = [iB jB][iT jT]`. For a *quarter* `xy`, with `x` in `{L, R}` and `y` in `{B, T}`, the *quarter rule* is

    (R4 xy)    [ey f]^[e ix] = [ex f]^[e iy]    for all different cells i, e, f.

**Theorem.** Let `Y` be a set of at most two quarters. There is a sofic group with elements `[a b]`, all different from 1, that satisfy (R1), (R2), (R3) and (R4 xy) for all `xy` in `Y`.

With all four quarters this is false: by `swaps-of-halves-that-determine-brin-2v` the elements then generate a quotient of `2V`, which is not sofic unless it is trivial. **With three quarters we do not know.** The symmetries of the square permute the quarters, so this is one question, for example for `LB, LT, RB`.

**The idea, for `LB` and `LT`.** For a pair of opposite quarters read both directions as one; this is Thompson's group `V`. For neighbouring quarters let the second direction insert a letter behind the first zero of a 0/1 sequence. Then `B` and `T` commute with writing 1 in front (`L`), but they have infinitely many pieces, one for each number of ones in front. Permutation models can carry only finitely many changes, so the insertion has to stop somewhere. If it stops at a fixed or at an independent place, the two halves that are put together later disagree about the place. The way out: *the place is written in the data, and one of the two halves carries it.* Some points of the form (finite word)000... are marked, rarely and at random. The insertion runs down the line `000..., 1000..., 11000..., ...` until the first marked point. The map `B` leaves the points of this line, up to and including the first marked one, where they are, so the half `B` knows the place, and when it gets a new partner `T` it takes the place along. In this way cutting a random marking into `B` and `T` is a bijection from (almost all) markings to pairs of markings and preserves probabilities. For markings (R1) to (R3) then hold without error, and (R4) for `LB` and `LT` fails only if the very first point is marked. The step from markings to permutations of finite sets adds a small set of bad states.

**Three quarters: what we know** (an attempt, not reviewed). Take `LB`, `RB`, `LT`.

- *The rules say that there is one twist.* Let the moves act on 6-tuples of elements of a set `A` with two bijections `a -> (aL, aR)`, `a -> (aB, aT)` onto the set of pairs, as in the proof. Then the three rules hold if and only if always `aLB = aBL`, `aRB = aBR`, `aLT = aTL`, and `aTR = u(aRT)` with one bijection `u` of `A` that does not depend on `a`. The fourth rule says `u = 1`.
- *Such a twist exists.* On pairs `(x, y)` of 0/1 sequences let `L, R` write 1, 0 in front of `x`, and let `B` write 0 in front of `y`. Let `T` first change the letter directly behind the first zero of `x`, and then write 1 in front of `y`. The three rules hold and the fourth does not ([program](artifacts/three_quarter_rules_with_a_twist.py)). We do not know whether this group is sofic.
- *Both directions now copy themselves for one letter.* A left-right move is the product of its restrictions to the strips `B^k T`, and these are copies of each other. A bottom-top move is the product of its restrictions to the strips `L^k R`, which are copies of each other too. In the theorem above only one of the two directions does this, and it is harmless. Do both together exclude finite models? The criterion `one-mirrored-cheap-copy-excludes-matrix-models` asks for cheap copies of one group that contains both kinds of moves. The twist makes our copies of such a group expensive.

**What it means for the search for small tables.** In `smallest-table-only-nonsofic-groups-fill` the quarter rules are what separates `2V` from sofic groups. (R1) to (R3) and only two quarter rules are not enough for this: in the sofic group of the theorem they hold and no swap is trivial. We do not exclude a table that also forces other words to be different.

**Not shown.** The explicit group `E` of maps of 0/1 sequences in `swaps-of-halves-that-determine-brin-2v` satisfies the same rules. We do not show that `E` is sofic. The sofic group of the theorem is made from permutations.

**Check by program.** The program tests (R1), (R3) and (R4) for all cells, and (R2) on a random sample of its 94,617 instances (about two thirds for markings, one percent for pointer states). There was no failure of (R1) to (R3), and (R4) for `LB` and `LT` held in every tested state in which the first point is not marked.

**What was known.** The question is from this project (2026-12-16). The pointer states come from Chaudkhari, Juschenko and Muliarchyk (arXiv:2610.25415), the stopping marks from `subexponential-activity-rn-groups-are-sofic`. The proof does not need the preprint; that `V` is sofic is also proved in `subexponential-activity-rn-groups-are-sofic`.

**Review.** One independent AI reader checked every step and tested Lemma 3 on all instances of the rules with code of their own (2026-12-16). No outside mathematician has read the proof.
