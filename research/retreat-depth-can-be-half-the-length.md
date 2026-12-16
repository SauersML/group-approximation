---
rg: 2
id: retreat-depth-can-be-half-the-length
kind: claim
title: "Retreat depth can be exactly half of the word length: for each n, lamps on a ring of n+1 places with a walker on the line have an element of length 2n and retreat depth n"
distinct_from:
  deep-dead-ends-for-every-generating-set: "that makes the retreat depth unbounded in one group for every generating set, without control of its ratio to the length; here the ratio is exactly 1/2, but the group changes with n"
  one-group-with-retreat-depth-near-half-the-length: "that has a single group with infinitely many elements whose ratio tends to 1/2, and a long proof; here each group gives one such element, with ratio exactly 1/2, and the proof is short"
---

**In plain words.** In the Cayley graph of an infinite group, the *retreat depth* of a place says how far back towards the entrance one must go before one can get away for good. It is never more than half of the length of the place. Can it be that large? Yes. Put `n + 1` lamps on a ring and let a walker go up and down an endless staircase that winds around the ring. To switch on all lamps and come back to the start takes `2n` steps. But whoever is `n` steps up or down has passed every lamp on the way, so there every pattern of lamps costs only `n` steps. Every way to infinity leads through such a place.

**Words.** `S` is a finite generating set of an infinite group `G`, `|g|` is the word length and `B(r)` the ball. The *retreat depth* `rd(g)` is the least `d ≥ 0` such that `g` lies in an infinite component of the Cayley graph without `B(|g| - d - 1)`.

## Statement

For `n ≥ 1` let `V_n` be the group of all functions `Z/(n+1) -> Z/2`, let `t` act on it by the cyclic shift, and let `G_n = V_n ⋊ <t>` with `t` of infinite order. Let `a` in `V_n` be the lamp at place 0, and take the generating set `S = { a^i t^{±1} a^j : i, j in {0,1} }`. Then the element `x` of `V_n` with all lamps on has

`|x| = 2n` and `rd(x) = n`.

So the bound `rd(g) ≤ |g|/2`, valid in every infinite finitely generated group, is attained at every even length.

DERIVATION
retreat-depth-can-be-half-the-length-proof

## What this answers, and what it does not

L. Brieussel and A. Gournay (*Connectedness of spheres in Cayley graphs*, arXiv:1606.02506, Question 9.3; Algebra and Discrete Mathematics 26:2, 2018) recall the bound `rd(x) ≤ |x|/2` (their Corollary after Proposition 5 of Funar, Giannoudovardi and Otera), note that in the known examples `rd(x) ≤ |x|/4`, and ask: "Can the ratio rd(x)/|x| be arbitrarily close to 1/2?" As the question is worded, the answer is yes, by the very simple groups above.

**It does not answer the harder question.** B. Gapinski, M. Horak and T. Weber (*Strong depth and quasigeodesics in finitely generated groups*, Involve 9:3, 2016, 367–377) prove the same bound for the strong depth `σ` (Theorem 2.2), report families with ratio up to 1/4, and ask on p. 372 for *one* group `G` in which the upper limit of `σ(g)/|g|` for `|g| -> ∞` is 1/2. In each single `G_n` the ratio tends to 0: once the walker is at least `n` steps away from the start, walking on never shortens the way back, so only finitely many elements have `rd > 0`. That question is answered in [another page](one-group-with-retreat-depth-near-half-the-length.md), with much more work.

**Two remarks.**

- For very short elements the ratio 1/2 costs nothing. If `F ≠ 1` is a finite normal subgroup of an infinite group and `S` is a finite union of cosets of `F` that generates the group, with `S = S^-1` and `S ∩ F` empty, then each `x ≠ 1` in `F` has length 2, and all its neighbours have length 1. So `rd(x) ≥ 1`, and the general bound gives `rd(x) = 1`. The point of the groups `G_n` is that the length is as large as one likes.
- The bound `|x|/4` for lamps on the whole line, with the generators `a^i t^{±1} a^j`, has an exception at length 2: the single lamp at place 0, with the walker at 0. All its neighbours have length 1, so its retreat depth is 1 for the same reason.

**Search.** Looked for earlier answers on 2026-12-16: three web searches (excerpts only), the index of this repository, the source of arXiv:1606.02506, pages 367–373 of the article in Involve. Of the six papers that cite arXiv:1606.02506 according to Semantic Scholar, only E. Silva's (arXiv:2206.08775v2) speaks about retreat depth, and it does not discuss the ratio to the length. We found no earlier answer. The example is so simple that it may well be known to experts.

**Test.** Breadth-first search for `n = 1, ..., 6` gives lengths 2, 4, 6, 8, 10, 12 and retreat depths 1, 2, 3, 4, 5, 6.
