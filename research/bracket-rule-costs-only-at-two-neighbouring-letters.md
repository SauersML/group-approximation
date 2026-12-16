---
rg: 2
id: bracket-rule-costs-only-at-two-neighbouring-letters
kind: claim
title: Finite Latin squares containing a piece of a group can obey the bracket rule almost everywhere, for every group, except where two neighbouring letters come from the piece; there it means sofic, and together with the other places it means LEF
distinct_from:
  sofic-groups-without-ergodic-centralizer: that gives a sofic group without an ergodic centralizer; this shows that one more demand on Latin squares forces an ergodic centralizer.
  imitation-by-matrices-is-perfect-or-guessing: that is about unitary matrices and one kind of error; this is about finite Latin squares and compares the eight places where brackets can be counted.
---
**Setting.** A *Latin square* is a finite set `Q` with a product `x*y` such that each row and each column of the table contains every element once. It has a *unit* `1` if `1*x = x = x*1`. Let `G` be a group and `F` a finite subset with `1` in `F`. `Q` *contains the table of `F`* if `F` is a subset of `Q` and `a*b = ab` whenever `a, b, ab` are in `F`.

The *bracket rule* is `(x*y)*z = x*(y*z)`. We count how often it fails, in eight ways: for each of the three places we say whether the letter there is a fixed element of `F` (written `F`) or runs through all of `Q` (written `.`). For example, `FF.` *fails at most with share `e`* if for all `a, b` in `F` with `ab` in `F` the rule `(a*b)*c = a*(b*c)` fails for at most `e|Q|` elements `c` of `Q`. And `F..` fails at most with share `e` if for each `a` in `F` it fails for at most `e|Q|^2` pairs `(b,c)`. If two neighbouring letters are in `F`, we ask only about those whose product is in `F`; in `FFF` also the product of all three has to be in `F`.

A group is *LEF* if every finite piece of its table is contained in a finite group. *Sofic* has its usual meaning (Gromov, Weiss).

## Statement

Let `G` be any group.

1. **Six places are free.** For every `F` and every `e > 0` there is a Latin square with unit that contains the table of `F` and in which each of

       ...   F..   .F.   ..F   F.F   FFF

   fails at most with share `e`. In `FFF` there is no failure, and in `F.F` there are at most `2|F|` exceptions `b`, however large the square is.

2. **Two neighbours are sofic.** `G` is sofic if and only if for every `F` and `e > 0` some Latin square contains the table of `F` and `FF.` fails at most with share `e`. The same holds for `.FF`. If `G` is sofic, there are Latin squares with unit in which `FF.`, `.FF`, `F.F`, `FFF` and `...` fail at most with share `e`, all at once.

3. **All places together are LEF.** Suppose that for every `F` some Latin square contains the table of `F` such that `...` fails at most with share `1/25600`, `F..` with share `1/100`, and `FF.` with share `1/2`. Then `G` is LEF. (Conversely, if `G` is LEF, finite groups contain the table of `F`, and nothing fails.)

4. **No exception at all is LEF.** Fix one of the eight places other than `FFF`. `G` is LEF if and only if for every `F` some Latin square with unit contains the table of `F` and the rule never fails at this place.

5. **Between.** Let `G` be countable. Suppose that for every `F` and `e > 0` some Latin square contains the table of `F` such that `FF.` and `F..` both fail at most with share `e`. Then `G` has a sofic embedding whose centralizer is ergodic. Not every sofic group has that (`sofic-groups-without-ergodic-centralizer`).

## In plain words

Every infinite group has perfect finite pictures if one gives up only the rule `(ab)c = a(bc)`: this is an old remark (Evans; Glebsky and Gordon; Ziman). How much of the rule must be given up? By part 1, almost nothing, if one counts over the whole picture: the group hides in a small corner of a square that is a finite group everywhere else. So a large share of correct brackets says nothing about the group. The rule has a price only where two neighbouring letters come from the group and the third one is anywhere, that is, at `FF.` and its mirror image `.FF`. There the price is zero exactly for the sofic groups.

In `F.F` a bounded number of exceptions is free for every group, and no exception is possible for LEF groups only.

## What was known

- Every partial Latin square of order `k` sits in a Latin square of every order `n >= 2k` (T. Evans, *Embedding incomplete latin squares*, Amer. Math. Monthly 67 (1960)). So `FFF` is free. For groups this was used by L. Glebsky and E. Gordon (arXiv:math/0201101, Proposition 4) and M. Ziman (Quasigroups and Related Systems 11 (2004)).
- The equivalence of `FF.` with sofic was known: M. Vodicka and P. Zlatos (arXiv:1810.07575v2, Section 6) use `FF.`, together with `1*q = q` for most `q`, as their definition of sofic. For the equivalence with the usual definition they refer to L. Glebsky and E. Gordon, *On approximation of amenable groups by finite quasigroups* (J. Math. Sci. 140 (2007), 369-375). *Correction, 16 December 2026:* an earlier version of this page repeated this credit without having seen the paper. We have now read the Russian original (Zap. Nauchn. Sem. POMI 326 (2005), 48-58). It is about amenable groups; it does not mention sofic groups, and we did not find the equivalence in it. So we do not know who proved it first. The proof page proves it in full.
- That a product with at least 99% of the brackets right is close to a finite group is a theorem of E. Levi (see the introduction of W. T. Gowers and J. Long, arXiv:1904.08732). For Latin squares the proof page builds a finite group from the rows by a short argument of its own; it does not show that this group is close to the square, since we do not need it.
- We found no text that compares the eight places, or parts 1, 3, 4 and 5 (five web searches and this repository, 16 December 2026).

## Not decided

- *Which groups does part 5 describe?* LEF groups are among them, and so are all amenable groups (`amenable-groups-keep-seven-of-eight-bracket-places`). Is every group with an ergodic centralizer?
- *Boundedly many exceptions in `FF.`* Suppose that for every `F` there are arbitrarily large squares in which `FF.` fails for at most `C(F)` elements `c`. Is `G` LEF? The mistakes cannot always be repaired, not even for `Z^2`: surfaces tiled by squares, with a few corners where the angle is not 360 degrees, give permutations `x, y` of any number of squares for which `xy = yx` fails at a bounded number of squares. (`Z^2` is LEF for other reasons.) See `near-actions-of-nilpotent-groups` for what such mistakes look like.

## Attempts

This section is not part of the statement, and the review does not cover it.

- *One number for all brackets.* The first plan was to take the largest share of correct brackets over all Latin squares that contain the table of `F`, and to show that a share near 1 means LEF. Part 1 refutes this: the share tends to 1 for every group. The plan works if the brackets with one and with two letters in `F` are counted too (Part 3).
- *Does an ergodic centralizer give squares as in part 5?* Tried: choose the columns `R_c` at random among the permutations that nearly commute with the given permutations of `F`. It breaks at one step. In a Latin square every pair (point, value) belongs to exactly one column, so the random choice must be uniform on single pairs of points. Ergodicity gives this only for sets of positive measure. It would revive the attempt if the finite models could be changed so that their near symmetries move each point to every other point with nearly equal chances.

Route: `bracket-rule-costs-only-at-two-neighbouring-letters-proof`.
