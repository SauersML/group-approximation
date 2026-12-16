---
rg: 2
id: one-way-streets-make-the-janzen-wise-group-sofic
kind: claim
title: "The Janzen-Wise group is sofic if four permutations and one sign function can satisfy seven rules up to an arbitrarily small share of mistakes; without mistakes it is impossible"
distinct_from:
  one-street-colouring-makes-tree-lattices-sofic: that is the general theorem with a colouring; this shows that for the smallest lattice the colouring comes for free, except for one sign.
  leighton-with-few-mistakes-for-square-complexes: that lists this lattice as test case T1; this turns the vertical half of T1 into a small finite problem.
---

**The group.** `Gamma = < a, b, x, y | axay, ax^-1by^-1, ay^-1b^-1x^-1, bxb^-1y^-1 >` is the lattice of Janzen and Wise. It acts simply transitively on the vertices of a product of two 4-regular trees, and it is not residually finite. It is the group of one of the two smallest twisted square complexes, with one vertex and 4 squares (test case T1 in
`leighton-with-few-mistakes-for-square-complexes`). We know of no proof that it is sofic.

**The seven rules.** Take a finite nonempty set `V`, four permutations `a, b, x, y` of `V`, written on the right, and a sign `s(v) = +1` or `-1` for each point `v`. The rules at a point `v` are:

- the four relators fix `v`, also if they are read from another starting letter;
- `s(vx) = s(v)`, `s(vya) = s(va)`, and `s(vb) = -s(va)`.

**Statement.**

1. If for every `eps > 0` there are such data for which all rules hold at all points except a share `eps`, then `Gamma` is sofic.
2. There are no data for which all rules hold at all points.

**What the sign means.** The vertical tree of `Gamma` is made of straight streets, the lines labelled `...xxx...` and `...yyy...`. Walking horizontally changes the names `x` and `y`, but it takes streets to streets. The sign says which way a street is one-way. The rules say that the direction is the same along the street and for all parallel streets.
Along `b^2` the name `x` comes back as `x^-1`: `s(vb^2) = -s(v)`. This is the only twist, and it is why one point, or any set on which `b^2` acts trivially, does not work.

**For a search.** For given permutations, to look for the signs that break the fewest rules is a problem of the type "maximum cut". If the smallest share of points with a broken rule goes to 0 along some sequence of finite sets, `Gamma` is sofic. By item 2 the share is never 0. The most natural finite sets do not work: the quotient of `Gamma` by `x^3, y^3` is an arithmetic
group (`janzen-wise-lattice-maps-onto-a-quaternion-lattice`), and on its congruence quotients of level prime to 6 the share of broken rules stays above a constant (`one-way-streets-fail-on-congruence-quotients`). So one should allow mistakes in the relators from the start.

**What it does not say.** If `Gamma` is sofic, we do not know whether such data exist. One set with a small share proves nothing.

## Search plan

**Not continued** (closed on 2026-12-16). No search was run, and none is planned. The section stays as a record.

*Written on 2026-12-16, before any search was run. The facts below were checked by hand by the author and are not refereed.*

**What is measured.** For data on `m` points let `E` be the number of pairs (point, broken rule), divided by `m`; there are seven rules, so `0 <= E <= 7`. Item 1 needs `E -> 0`. Only connected data count. Let `E(m)` be the smallest value that the search finds with `m` points.

**Fixed points of comparison.**

- *Trivial:* one point has `E = 1`; only the rule `s(vb) = -s(va)` is broken.
- *An exact action:* the action on 12 points through `PGL_2(11)` that Caprace and Vast print (https://arxiv.org/abs/2606.03616v1, Proposition 2.2) has `E = 1` for the best signs. Proof: the first two sign rules ask that `s` is constant on eight triples, `{1,8,11}, {2,5,7}, {3,10,12}, {4,6,9}` and `{5,6,9}, {3,4,10}, {1,2,7}, {8,11,12}`; a triple that is not constant breaks two
  rules. The third rule is broken at the points 1 and 4, where `va = vb`. At the other ten points it asks for different signs on `10-4, 7-11, 12-3, 8-10, 4-9, 3-6, 9-2, 6-7, 11-12, 2-8`. Each of these pairs is joined by one triple or by two triples with a common point, and each triple is used by two pairs. So with `k` triples that are not constant at most `2k` pairs have different signs, and at least `2k + 2 + (10 - 2k) = 12` rules are broken.
- *Lower bound:* `E >= 1/m`, because every connected piece has a broken rule (item 2).
- *Copies:* two copies can be joined by exchanging the images under `b` of one point and its copy, which breaks at most 8 rules. So the true minimum for `km` points is at most the one for `m` points plus `8/m`. If the curve found by a search rises, this shows that the search is weak, and nothing else.

**What pure chance would give (heuristic).** For random permutations a relator closes at a given point with probability about `1/m`. There are `(m!)^4` choices of four permutations, and each structure without symmetries is counted `m!` times. So structures with on average `R` broken relators per point are expected only for `R >= 1 - C/log m`; the limit 1 is the Euler characteristic of the square complex, `1 - 4 + 4`. Lucky cases also become rarer with the
size. So chance gives no fall at all: the curve should rise slowly towards 1 or stay there.

**How fast a true yes might fall.** The theorem needs no speed. The one family that we know, for the nine squares in `nine-square-complexes-almost-share-a-finite-cover`, has a share of about `4 log 9 / log m`, and it gets below one half only from 26 million points on. If the truth here is like this, a search with a few hundred points sees nothing. So a negative result will say nothing about the question.

**Controls, with the same program and the same time.**

- *A case where the answer is no.* Change the second sign rule to `s(vya) = -s(va)`. Then `E >= 1/2` for all data. Proof: if the relator `bxb^-1y^-1` closes at `v`, then `vbx = vyb`; the first and third rule give `s(vbx) = -s(va)`, and the third and the changed second rule give `s(vyb) = s(va)`. So each `v` has a broken rule among five instances, and an instance is used for at most two points `v`.
- *A case where the answer is yes.* Keep the four relators and ask only for a sign `t` with `t(vb^2) = -t(v)`. The action on 12 points solves this exactly, because `b` is a 12-cycle there.

**The run.** Sizes 12, 24, 48, 96, 192, 384, from random starts and from joined copies of the 12-point action; at most two minutes in all.

**The decision, fixed in advance.**

1. The run counts only if the program finds `E = 0` for the yes-case with 12 points from a random start, and never reports less than 1/2 for the no-case.
2. *Sign of life:* `E(96) <= 0.8 E(24)`, `E(384) <= 0.8 E(96)` and `E(384) < 1/2`, and the no-case does not fall in the same way. A law `C/log m` gives the factors 0.70 and 0.77; one mistake per connected piece would give 1/4.
3. *No sign:* both factors are above 0.9. Everything else is undecided. The bounds are not changed afterwards.
4. A sign of life is not evidence for soficity. It is a reason to look at the best examples for a pattern that can be continued to all sizes and proved.
